module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.CechExplicitComparison

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- The conormal comparison of embedding charts takes the class of a global
equation to the class of its pullback along the ambient map. -/
theorem coneSpecialization_conormalImage {W : RelativeConeEmbeddingChart p}
    {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W')
    (a : Γ(W.i.ker.sheaf, ⊤)) (a' : Γ(W'.i.ker.sheaf, ⊤))
    (ha : (W'.i.ker.sheafι.val.app (op ⊤)).hom a' =
      sq.r.appTop.hom ((W.i.ker.sheafι.val.app (op ⊤)).hom a)) :
    letI := W.isClosedImmersion
    letI := W'.isClosedImmersion
    sq.conormalSection (Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤
      (W.i.pullbackSections W.i.ker.sheaf ⊤ a)) =
    Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.inv ⊤
      (W'.i.pullbackSections W'.i.ker.sheaf ⊤ a') := by
  letI := W.isClosedImmersion
  letI := W'.isClosedImmersion
  rw [Stacks.ArtinSchreier.appTop_eq_appLE] at ha
  have h := HodgeAtoms.conormalSquareMap_app_class sq.comm ⊤ ⊤ _ a a' ha le_top
  rw [sq.conormalSection_def]
  exact h.trans (congrArg (fun s => Scheme.Modules.Hom.app
    W'.i.conormalObjIsoPullbackKer.inv ⊤ s) (W'.i.pullbackSectionsLE_top W'.i.ker.sheaf a'))

end HodgeAtoms.Stack
