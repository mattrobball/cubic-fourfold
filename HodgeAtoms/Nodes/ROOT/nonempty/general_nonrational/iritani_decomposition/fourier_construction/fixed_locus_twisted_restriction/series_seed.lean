module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_seed

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)



/-- The comparison over the initial relabelled curve uses the
obstruction map transported by the isomorphism on its sections. -/
theorem bigJFixed_series_seed {Q : StackInGroupoids.{0}} {I : Type*}
    {X U : D[Q]} (src : Prop) (B : Fin 1 → D[Q])
    (R : ∀ j : Fin 0, BigJFixedBasedPiece X (B j.succ)) (F : BigJFixedBasedPiece X U)
    (s : I → ∀ X : D[Q], X ⟶ X) (L : Fin 0 → I → D[Q]) (res : ∀ i, U ⟶ B i)
    (hs : ∀ ι, ∀ {A B : D[Q]} (f : A ⟶ B), s ι A ≫ f = f ≫ s ι B) :
    bigJFixed_based_series src B
      ⟨F.G,F.P,F.p,F.t,F.m,F.l,complexDualMap (res 0) ≫ F.ψ⟩ R F s L res := by
  refine (bigJFixed_based_series_iff ..).mpr fun D hC _ => ?_
  have aux : ∀ T : BigJFixedBasedPiece X (B 0),
      T = ⟨F.G,F.P,F.p,F.t,F.m,F.l,complexDualMap (res 0) ≫ F.ψ⟩ →
      ∃ (j : F.P ≅ T.P) (a : F.G ≅ T.G),
        F.t ≫ j.hom = a.hom ≫ T.t ∧ F.l ≫ a.hom = a.hom ≫ T.l ∧
        complexDualMap (res 0) ≫ F.ψ ≫ a.hom = T.ψ ∧ F.p ≫ a.hom = T.p := by
    rintro _ rfl
    exact ⟨Iso.refl _,Iso.refl _,by simp⟩
  obtain ⟨j,a,ht,hl,hψ,hp⟩ := aux _ hC
  refine bigJFixed_based_seed src B (fun i => (D i).P) (fun i => (D i).G)
    (fun i => (D i).t) (fun i => (D i).l) (fun i => (D i).ψ)
    (fun i => (D i).p) (fun i => (D i).m) F.p F.t F.l F.ψ s L res hs j a ht hl hψ hp

end HodgeAtoms.Stack
