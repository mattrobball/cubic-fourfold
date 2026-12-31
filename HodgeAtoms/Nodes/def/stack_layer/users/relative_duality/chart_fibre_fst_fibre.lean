module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullback_small_eq_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product_public.chartFibreFst

/-! # The fibre comparison functor for chart fibre products -/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂)) (T : Scheme.{u})
  (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace U₁.V).toSchPseudofunctor)

/-- The chart projection as a morphism of stacks of algebraic spaces. -/
def chartFibreFstSpaceHom : (ofAlgSpace (⟨chartFibrePresheaf U₁ U₂, hW⟩ : AlgSpace.{u})).toSchPseudofunctor ⟶
    (ofAlgSpace U₁.V).toSchPseudofunctor :=
  algebraicSpaceStackMap
    ({ hom := chartFibreFst U₁ U₂ } : (⟨chartFibrePresheaf U₁ U₂, hW⟩ : AlgSpace.{u}) ⟶ U₁.V)

/-- The fibre identification: base change of the chart projection along a scheme map
is the base change of the second chart, fibre by fibre. -/
def chartFibreFstFibre : ∀ b : Scheme.{u}ᵒᵖ,
    Limits.CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor ((t.vcomp U₁.v).app ⟨b⟩).toFunctor ⥤
      Limits.CategoricalPullback ((chartFibreFstSpaceHom U₁ U₂ hW).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  fun b =>
    { obj := fun q =>
        let w : (chartFibrePresheaf U₁ U₂).obj b :=
          ⟨Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj q.snd)),
            Discrete.mk (pt U₂.V.obj q.fst), q.iso.symm⟩
        ⟨ULift.up (Discrete.mk w), q.snd, Iso.refl _⟩,
          map := fun {x y} m =>
            { fst := ⟨by
                have Ey := hom_eq U₂.V.obj m.fst
                have Eτ := hom_eq (yoneda.obj T) m.snd
                have hsc : x.snd = y.snd := by
                  have eta_x : x.snd =
                      ULift.up (Discrete.mk (pt (yoneda.obj T) x.snd)) := rfl
                  have eta_y : y.snd =
                      ULift.up (Discrete.mk (pt (yoneda.obj T) y.snd)) := rfl
                  rw [eta_x, eta_y, Eτ]
                have Et1 : pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd) =
                    pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd) :=
                  congrArg (pt U₁.V.obj)
                    (congrArg ((t.app ⟨b⟩).toFunctor.obj) hsc)
                apply categoricalPullback_small_eq_of_hom
                refine ⟨⟨Et1⟩, ⟨Ey⟩, ?_⟩
                have e1 : (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor).map
                      (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                        Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd))) =
                    ((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd := by
                  have hleft : (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor).map
                        (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                          Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd))) =
                      (U₁.v.app ⟨b⟩).toFunctor.map (CategoryTheory.ULift.upFunctor.map
                        (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                          Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd)))) := rfl
                  have hright : ((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd =
                      (U₁.v.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) := rfl
                  have hinner : CategoryTheory.ULift.upFunctor.map
                        (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                          Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd))) =
                      (t.app ⟨b⟩).toFunctor.map m.snd := Discrete.hom_eq
                  rw [hleft, hright]
                  exact congrArg _ hinner
                have e2 : (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor).map
                      (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                        Discrete.mk (pt U₂.V.obj y.fst)) =
                    (U₂.v.app ⟨b⟩).toFunctor.map m.fst := by
                  have hleft2 : (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor).map
                        (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                          Discrete.mk (pt U₂.V.obj y.fst)) =
                      (U₂.v.app ⟨b⟩).toFunctor.map (CategoryTheory.ULift.upFunctor.map
                        (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                          Discrete.mk (pt U₂.V.obj y.fst))) := rfl
                  have hinner2 : CategoryTheory.ULift.upFunctor.map
                        (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                          Discrete.mk (pt U₂.V.obj y.fst)) =
                      m.fst := Discrete.hom_eq
                  rw [hleft2]
                  exact congrArg _ hinner2
                rw [e1, e2]
                have hm := m.w
                show ((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd ≫
                      (y.iso.symm.hom) =
                    (x.iso.symm.hom) ≫
                      (U₂.v.app ⟨b⟩).toFunctor.map m.fst
                refine (cancel_epi x.iso.hom).mp ?_
                have hleft_eq : x.iso.hom ≫
                      (((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd ≫
                        (y.iso.symm.hom)) =
                    (U₂.v.app ⟨b⟩).toFunctor.map m.fst := by
                  erw [← Category.assoc, ← hm]
                  simp
                have hright_eq : x.iso.hom ≫
                      ((x.iso.symm.hom) ≫
                        (U₂.v.app ⟨b⟩).toFunctor.map m.fst) =
                    (U₂.v.app ⟨b⟩).toFunctor.map m.fst := by
                  simp
                rw [hleft_eq, hright_eq]⟩
              snd := m.snd
              w := Discrete.hom_eq },
          map_id := fun x => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq,
          map_comp := fun {x y z} k l => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq }
end HodgeAtoms.Stack
