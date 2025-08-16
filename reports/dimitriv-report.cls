\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{dimitriv-report}

\DeclareOption*{\PassOptionsToClass{\CurrentOption}{article}}
\ProcessOptions
\LoadClass{article}

\usepackage[letterpaper,
            lmargin=1.5in,
            rmargin=1.0in,
            tmargin=1.0in,
            bmargin=1.0in]{geometry}  % Easily set margins 
\usepackage[title,titletoc]{appendix} % Configure appendix formatting
\usepackage{fancyhdr}
\usepackage{setspace}
\usepackage[plainpages=false,
            pdfpagelabels]{hyperref}  % Get nice PDF links

%
% Initially define all of our variables as empty
%
\gdef\@ReportDay{}
\gdef\@ReportMonth{}
\gdef\@ReportYear{}
\gdef\@ReportMajor{}
\gdef\@ReportDepartment{}
\gdef\@ReportDocumentType{}
\gdef\@ProposalAuthor{}
\gdef\@title{}
\gdef\@subtitle{}


\newcommand{\reportday}[1]          {\ifx\empty#1\else \gdef\@ReportDay{#1}            \fi}
\newcommand{\reportmonth}[1]        {\ifx\empty#1\else \gdef\@ReportMonth{#1}          \fi}
\newcommand{\reportyear}[1]         {\ifx\empty#1\else \gdef\@ReportYear{#1}           \fi}
\newcommand{\major}[1]                {\ifx\empty#1\else \gdef\@ReportMajor{#1}          \fi}
\newcommand{\department}[1]           {\ifx\empty#1\else \gdef\@ReportDepartment{#1}     \fi}
\newcommand{\documenttype}[1]         {\ifx\empty#1\else \gdef\@ReportDocumentType{#1}   \fi}
\renewcommand{\author}[1]             {\ifx\empty#1\else \gdef\@ReportAuthor{#1}         \fi}
\renewcommand{\title}[1]              {\ifx\empty#1\else \gdef\@title{#1}                  \fi}
\newcommand{\subtitle}[1]           {\ifx\empty#1\else \gdef\@subtitle{#1}               \fi}


%
% Some commands to get the values of our variables
%
\newcommand{\thereportday}{%
    \ifx\@ReportDay\@empty
        \PackageError{dimitriv-report}{'reportday' has not been defined}\@ehc
    \else
        \@ReportDay
    \fi
}

\newcommand{\thereportmonth}{%
    \ifx\@ReportMonth\@empty
        \PackageError{dimitriv-report}{'reportmonth' has not been defined}\@ehc
    \else
        \@ReportMonth
    \fi
}

\newcommand{\thereportyear}{%
    \ifx\@ReportYear\@empty
        \PackageError{dimitriv-report}{'reportyear' has not been defined}\@ehc
    \else
        \@ReportYear
    \fi
}

\newcommand{\themajor}{%
    \ifx\@ReportMajor\@empty
        \PackageError{dimitriv-report}{'major' has not been defined}\@ehc
    \else
        \@ReportMajor
    \fi
}

\newcommand{\thedepartment}{%
    \ifx\@ReportDepartment\@empty
        \PackageError{dimitriv-report}{'department' has not been defined}\@ehc
    \else
        \@ReportDepartment
    \fi
}

\newcommand{\thedocumenttype}{%
    \ifx\@ReportDocumentType\@empty
        \PackageError{dimitriv-report}{'documenttype' has not been defined}\@ehc
    \else
        \@ReportDocumentType
    \fi
}


\newcommand{\theauthor}{%
    \ifx\@ReportAuthor\@empty
        \PackageError{dimitriv-report}{'author' has not been defined}\@ehc
    \else
        \@ReportAuthor
    \fi
}

\newcommand{\thetitle}{%
    \ifx\@title\@empty
        \PackageError{dimitriv-report}{'title' has not been defined}\@ehc
    \else
        \@title
    \fi
}
\newcommand{\thesubtitle}{%
    \ifx\@title\@empty
        \PackageError{dimitriv-report}{'subtitle' has not been defined}\@ehc
    \else
        \@subtitle
    \fi
}


% Make the Table of Contents title read 'Outline'
\renewcommand\contentsname{\Large{Outline}}

% Make the References title read 'Bibliography'
\renewcommand\refname{\Large{Bibliography}}

% A command to control the line spacing
\newcommand{\newlinestretch}[1]{\renewcommand{\baselinestretch}{#1}\normalsize}

% Use a nice font when displaying source listings
\renewcommand{\ttdefault}{pcr}


%
% Format of the title page body
%
\renewcommand{\maketitle}{%
    %% \lhead{\theauthor}
    \chead{\empty}
    \rhead{\thetitle}
    \lfoot{\empty}
    \cfoot{\thepage}
    \rfoot{\empty}

    \begin{titlepage}
    \singlespacing
    \pagestyle{empty}

     \begin{center}
        {\ }\\[1in]
        \newlinestretch{1.5}
        {\sc{{\Large \thetitle }}}\\
        \ {\sc{{\Large \thesubtitle }}}\ \\ \ \\ \ \\ 
        \rule{4in}{0.5pt}\\[2.5ex]
%%        A {\thedocumenttype} by \\
        \theauthor \\ \ \\ 
%%         {\tt dimitris@microsoft.com }  \\ 
         \thedepartment \\ \    \\ \ \\ \ \\ \ \\ \ \\ \ \\ \ \\ \ \\ \ \\  
%%        {\thereportday} {\thereportmonth} {\thereportyear} \\[2.5ex]
        {\thereportmonth} {\thereportyear} \\[2.5ex] \ \\ \ \\ \
        \rule{4in}{0.5pt} \\[2.5ex]
%%        Submitted to the graduate faculty of the\\
%%        in partial fulfillment of the requirements\\
%%        for the {\thedocumenttype} and\\
%%        subsequent Ph.D. in {\themajor}\\[2.5ex]
%%        \rule{4in}{0.5pt}\\[2.5ex]
%%         \newlinestretch{1.2}
%%         Committee members:\\ \ \\ 
%%         \indent {\thecommitteechair} (Chair) \\
%%         \ifx \@ReportMemberOne   \empty \else \indent\@ReportMemberOne \hfill \\   \fi
%%         \ifx \@ReportMemberTwo   \empty \else \indent\@ReportMemberTwo\\   \fi
%%         \ifx \@ReportMemberThree \empty \else \indent\@ReportMemberThree\\ \fi
%%         \ifx \@ReportMemberFour  \empty \else \indent\@ReportMemberFour\\  \fi
%%         \ifx \@ReportMemberFive  \empty \else \indent\@ReportMemberFive\\  \fi
%%        \ifx \@ReportMemberSix   \empty \else \indent\@ReportMemberSix\\   \fi
    \end{center}
    \end{titlepage}
}


%
% Command to generate bibliography
%
\newcommand{\makebibliography}[1]{%
    \singlespacing
    \bibliographystyle{plain}
    \phantomsection
    \addcontentsline{toc}{section}{Bibliography}
    \bibliography{#1}
}


%
% Redefine the 'abstract' environment to match the guidelines
%
\renewenvironment{abstract}{
%%     \doublespacing
    \begin{center}
        \Large{\textbf{Abstract}}
        \vspace{.1in}
    \end{center}
    \phantomsection
    \addcontentsline{toc}{section}{Abstract}
}{\par\singlespacing\newpage}

%
% Define the 'frontmatter' environment

\newenvironment{frontmatter}
  {\pagestyle{plain}\pagenumbering{roman}}
  {\cleardoublepage\pagenumbering{arabic}}


\setcounter{tocdepth}{3}
\setcounter{secnumdepth}{3}






\flushbottom
