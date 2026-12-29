# Dédoublements de sommets et nombre de réalisations réelles en dimension d ≥ 3

**Daniel Kanaan** · [ORCID 0009-0006-5641-1345](https://orcid.org/0009-0006-5641-1345) · [English](README.md)

Combien de configurations peut-on obtenir avec un seul jeu de longueurs de barres ? On part de l’octaèdre, on dédouble des sommets selon les règles de l’article, puis on joint le graphe à une clique de $d-3$ sommets. Pour chaque graphe étiqueté ainsi obtenu, à $N$ sommets en dimension $d\ge 3$, le nombre maximal de réalisations réelles régulières et injectives vaut

$$2^{N-d} F_{N-d}, \qquad F_0=0,\quad F_1=1,\quad F_{j+2}=F_{j+1}+F_j.$$

Un même jeu de longueurs positives permet d’atteindre ce maximum pour chaque graphe. On identifie les configurations qui se déduisent par translation et rotation. Les images en miroir comptent séparément. Pour l’octaèdre en dimension trois, on obtient $2^3 F_3=16$.

## Article et citation

Daniel Kanaan. *Vertex splits attaining a Fibonacci count of real frameworks in dimensions d ≥ 3*. [Hexagon 2612.11401v1](https://hexagonmath.org/2612.11401v1), 29 décembre 2026. [PDF](https://hexagonmath.org/pdf/2612.11401v1) · [Sources](https://hexagonmath.org/src/2612.11401v1/files) · [Citation](CITATION.cff).

Pour citer le résultat, utiliser l’article. Pour rendre compte d’une vérification, préciser aussi la version v1.0.0 du supplément Lean, son [empreinte SHA-256](SHA256SUMS.txt) et toute modification.

## Archive des preuves Lean

Télécharger [**Kanaan-Fibonacci-Lean-v1.zip**](https://github.com/cedredany-cyber/fibonacci-frameworks/releases/download/v1.0.0/Kanaan-Fibonacci-Lean-v1.zip) dans la [version v1.0.0](https://github.com/cedredany-cyber/fibonacci-frameworks/releases/tag/v1.0.0). Les archives de code créées automatiquement par GitHub contiennent uniquement la documentation et ses métadonnées. Comparer l’empreinte du ZIP nommé ci-dessus à celle de la page 14 de l’article. Suivre le [guide de vérification](REPRODUCIBILITY.md) avec Lean et Mathlib 4.36.0. Les sources Hexagon permettent aussi de reconstituer cette archive.

Le théorème 1 correspond à `FibAffine.Canonical.paper` dans `Lean/Referee.lean`. La vérification consignée a compilé 120 modules locaux et fait revérifier 2 489 déclarations par le noyau de Lean.

## Contributions et droits

Daniel Kanaan a conçu et dirigé le projet. Il a guidé le passage des exemples au théorème général et exigé un seul jeu de longueurs pour chaque graphe. Sous sa direction, ChatGPT et Codex d’OpenAI ont élaboré les arguments mathématiques, écrit les preuves Lean et les scripts, exécuté les vérifications, recherché les antériorités et rédigé le manuscrit. Ces contrôles font partie du travail de recherche. Aucune expertise indépendante n’est revendiquée.

Le dépôt sur Hexagon porte la licence [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). Cette notice n’accorde aucune licence supplémentaire sur l’article ou les preuves. Lean et Mathlib conservent leurs conditions propres.

[Premier travail sur les polytopes convexes](https://github.com/cedredany-cyber/winter-polytopes) · [Rigidité spatiale](https://github.com/cedredany-cyber/spatial-rigidity-v4) · [Toutes les prépublications](https://hexagonmath.org/users/user_a40399c6-9101-4e17-8327-a3421d6d1769)
