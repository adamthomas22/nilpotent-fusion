#!/usr/bin/perl
# Build the single-file arXiv source paper/nilpotent-fusion-arxiv.tex from paper/nilpotent-fusion.tex:
# the house style arthomas.sty becomes preamble commands, and compare.tex and tables.tex are pasted
# in at their \input lines.  Comment lines are dropped, since arXiv makes the source public.
# Run from the project directory:  perl tools/flatten_arxiv.pl [DIR]
# DIR (default: paper) holds nilpotent-fusion.tex, compare.tex and tables.tex.
use strict; use warnings;

my $dir = shift // 'paper';
sub slurp { my ($f) = @_; open my $h, '<:raw', "$dir/$f" or die "$f: $!"; local $/; my $s = <$h>; close $h; $s =~ s/\r\n/\n/g; return $s; }
sub nocomments { my ($s) = @_; return join '', grep { !/^\s*%/ } split /^/, $s; }

my $style = <<'STY';
\usepackage[a4paper,hmargin=20mm,vmargin=25mm]{geometry}
\usepackage[T1]{fontenc}
\usepackage{amsmath,amssymb,amsthm,mathtools,microtype}
\usepackage{booktabs,array}
\usepackage{enumitem}
\setlist[enumerate]{itemsep=3pt,topsep=3pt,leftmargin=*}
\setlist[enumerate,1]{label=\textup{(\roman*)}}
\setlist[enumerate,2]{label=\textup{(\alph*)}}
\theoremstyle{definition}
\newtheorem{theorem}{Theorem}
\newtheorem{maincorollary}[theorem]{Corollary}
\numberwithin{equation}{section}
\AtBeginDocument{\setlength{\parindent}{0pt}\setlength{\parskip}{6pt}}
\providecommand{\Lie}{\operatorname{Lie}}
\usepackage[colorlinks=true,allcolors=blue]{hyperref}
STY

my $tex = slurp('nilpotent-fusion.tex');
my $n = 0;
$n += ($tex =~ s/^\\usepackage\{arthomas\}\n/$style/m);
my $compare = nocomments(slurp('compare.tex'));
my $tables = nocomments(slurp('tables.tex'));
$n += ($tex =~ s/^\\input\{compare\}\n/$compare/m);
$n += ($tex =~ s/^\\input\{tables\}\n/$tables/m);
die "expected 3 substitutions, made $n\n" unless $n == 3;
die "a comment line is left\n" if grep { /^\s*%/ } split /^/, $tex;

open my $o, '>:raw', "$dir/nilpotent-fusion-arxiv.tex" or die $!;
print $o $tex;
close $o;
print "wrote $dir/nilpotent-fusion-arxiv.tex\n";
