module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api

public noncomputable section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
open AlgebraicGeometry
/-- A compatible scalar at each object acts functorially on a diagram
in the total Picard category, without changing its projection. -/
theorem normalPicardScaledFunctor {C : Type*} [Category* C]
    (n : C ⥤ P.CoGrothendieck)
    (s : ∀ z, O.obj.obj (op (n.obj z).base))
    (hs : ∀ {z w} (f : z ⟶ w), s z = O.obj.map (n.map f).base.op (s w)) :
    ∃ (Ψ : C ⥤ P.CoGrothendieck)
      (e : ∀ z, Ψ.obj z =
        (⟨(n.obj z).base, (L.scalar (n.obj z).base (s z)).obj (n.obj z).fiber⟩ :
          P.CoGrothendieck)),
      Ψ ⋙ Pseudofunctor.CoGrothendieck.forget P =
        n ⋙ Pseudofunctor.CoGrothendieck.forget P ∧
      ∀ {z w} (f : z ⟶ w), Ψ.map f ≫ eqToHom (e w) =
        eqToHom (e z) ≫ normalPicardScaledArrowFrom L (n.map f) (s w) (s z) (hs f) := by
  let Ψ : C ⥤ P.CoGrothendieck :=
    { obj := fun z => ⟨(n.obj z).base, (L.scalar (n.obj z).base (s z)).obj (n.obj z).fiber⟩
      map := fun {z w} f => normalPicardScaledArrowFrom L (n.map f) (s w) (s z) (hs f)
      map_id := by
        intro z
        have h := hs (𝟙 z)
        rw [n.map_id] at h
        exact (show ∀ (k : n.obj z ⟶ n.obj z) (hk : s z = O.obj.map k.base.op (s z)),
          k = 𝟙 _ → normalPicardScaledArrowFrom L k (s z) (s z) hk = 𝟙 _ from
          fun k hk eq => by subst k; exact normalPicardScaledArrowFrom_id L _ _ h)
          _ (hs (𝟙 z)) (n.map_id _)
      map_comp := by
        intro x y z f g
        have he : ∀ (k : n.obj x ⟶ n.obj z) (hk : s x = O.obj.map k.base.op (s z)),
            k = n.map f ≫ n.map g →
            normalPicardScaledArrowFrom L k (s z) (s x) hk =
              normalPicardScaledArrowFrom L (n.map f) (s y) (s x) (hs f) ≫
                normalPicardScaledArrowFrom L (n.map g) (s z) (s y) (hs g) := by
          intro k hk eq
          subst k
          exact normalPicardScaledArrowFrom_comp L _ _ _ _ _ (hs g) (hs f) hk
        exact he _ (hs (f ≫ g)) (n.map_comp f g) }
  refine ⟨Ψ, fun _ => rfl, ?_, fun f => ?_⟩
  · refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
    intro x y f
    apply heq_of_eq
    change (normalPicardScaledArrowFrom L (n.map f) _ _ (hs f)).base = (n.map f).base
    rw [normalPicardScaledArrowFrom_eq]
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- A strict comparison of test schemes transports all scalar sections and
commutes with restriction along all arrows. -/
theorem normalSmallScalars {C : Type*} [Category* C]
    (T U : C ⥤ AlgebraicGeometry.Scheme.{0}) (h : T = U) :
    ∃ s : ∀ z, Γ(T.obj z, ⊤) ≃+* Γ(U.obj z, ⊤),
      (∀ z r, HEq (s z r) r) ∧
      ∀ {z w} (f : z ⟶ w) (r : Γ(T.obj w, ⊤)),
        s z ((T.map f).appTop r) = (U.map f).appTop (s w r) := by
  subst U
  exact ⟨fun z => RingEquiv.refl _, fun _ _ => HEq.rfl, fun _ _ => rfl⟩

end HodgeAtoms.Stack
