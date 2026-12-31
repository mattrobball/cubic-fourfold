module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api
import TauCeti.CategoryTheory.Monoidal.Closed.Naturality

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
namespace HodgeAtoms

theorem dualityTargetTransport_of_isMonoidalIso
    {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    (G : C ⥤ C) [G.Monoidal] (eps : G ≅ 𝟭 C) [NatTrans.IsMonoidal eps.hom]
    {P O : C} (p : G.obj P ≅ P) (hp : p.hom = eps.hom.app P)
    (u : G.obj O ⟶ O) (hu : u = eps.hom.app O) :
    dualityTargetTransport G p u = eps.hom.app ((ihom P).obj O) := by
  obtain rfl : p = eps.app P := Iso.ext hp
  subst hu
  have hmu := NatTrans.IsMonoidal.tensor (τ := eps.hom) P ((ihom P).obj O)
  have h := CategoryTheory.Functor.ihomComparison_app_comp_map G (𝟭 C) eps.hom P O hmu
  rw [dualityTargetTransport_def, ← Category.assoc, h]
  have hpre : (MonoidalClosed.pre (eps.hom.app P)).app O ≫
      (MonoidalClosed.pre (eps.app P).inv).app O = 𝟙 _ := by
    have hcomp : (eps.app P).inv ≫ eps.hom.app P = 𝟙 P := Iso.inv_hom_id (eps.app P)
    have h3 := congrArg (fun t => (MonoidalClosed.pre t).app O) hcomp
    have h4 : (MonoidalClosed.pre (𝟙 P)).app O = 𝟙 _ := by simp
    rw [MonoidalClosed.pre_map, NatTrans.comp_app] at h3
    exact h3.trans h4
  have hId : ((𝟭 C).ihomComparison P).app O = 𝟙 _ := by
    apply uncurry_injective
    rw [CategoryTheory.Functor.uncurry_ihomComparison]
    simp only [MonoidalClosed.uncurry]
    rw [CategoryTheory.Adjunction.homEquiv_counit]
    simp
  have key : ∀ {a b c : C} (x : a ⟶ b) (y : b ⟶ b) (z : b ⟶ c) (w : c ⟶ b),
      y = 𝟙 b → z ≫ w = 𝟙 b → (x ≫ y ≫ z) ≫ w = x := by
    intro a b c x y z w hy hz
    rw [hy, Category.id_comp, Category.assoc, hz, Category.comp_id]
  exact key _ _ _ _ hId hpre

theorem dualTensorTransport_of_isMonoidalIso
    {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    (G : C ⥤ C) [G.Monoidal] (eps : G ≅ 𝟭 C) [NatTrans.IsMonoidal eps.hom]
    (A H : C) :
    dualTensorTransport G (eps.app A) (eps.hom.app H) =
      eps.hom.app ((ihom A).obj (𝟙_ C) ⊗ H) := by
  have hη : Functor.OplaxMonoidal.η G = eps.hom.app (𝟙_ C) := by
    have hu := NatTrans.IsMonoidal.unit (τ := eps.hom)
    rw [← cancel_epi (Functor.LaxMonoidal.ε G), hu]
    simp
  rw [dualTensorTransport_def,
    dualityTargetTransport_of_isMonoidalIso G eps (eps.app A) rfl _ hη]
  have hμ : Functor.LaxMonoidal.μ G ((ihom A).obj (𝟙_ C)) H ≫
        eps.hom.app (((ihom A).obj (𝟙_ C)) ⊗ H) =
      eps.hom.app ((ihom A).obj (𝟙_ C)) ⊗ₘ eps.hom.app H := by
    simpa using NatTrans.IsMonoidal.tensor (τ := eps.hom) ((ihom A).obj (𝟙_ C)) H
  rw [← hμ, ← Category.assoc]
  simp

/-- unit comparison -/
theorem unit_comparison_of_isMonoidalIso
    {C : Type*} [Category* C] [MonoidalCategory C]
    (G : C ⥤ C) [G.Monoidal] (eps : G ≅ 𝟭 C) [NatTrans.IsMonoidal eps.hom]
    {U : C} (q : 𝟙_ C ≅ U) (s : G.obj U ⟶ U)
    (hs : Functor.LaxMonoidal.ε G ≫ G.map q.hom ≫ s = q.hom) :
    s = eps.hom.app U := by
  have hu := NatTrans.IsMonoidal.unit (τ := eps.hom)
  have hn := eps.hom.naturality q.hom
  rw [← cancel_epi (G.map q.hom), ← cancel_epi (Functor.LaxMonoidal.ε G), hs, hn, ← Category.assoc, hu]
  simp
end HodgeAtoms#check @HodgeAtoms.unit_comparison_of_isMonoidalIso
