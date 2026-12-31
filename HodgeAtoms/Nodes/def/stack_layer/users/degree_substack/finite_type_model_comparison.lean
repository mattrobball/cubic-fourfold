module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.gw_stable_map_finite_type_model
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.marked_map_comparison_descends
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_map_factors_fg_subalgebra
public import Hironaka.Scheme.ProjectiveBundle.Defs

/-! # Two finite-type models of a genus-zero marked map have a common refinement -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Any two finite-type models of a genus-zero marked-map object over an affine scheme
`Spec A` over `Spec R` admit a common finite-type refinement. The comparison on the original
object is the one induced by the two model isomorphisms, with the canonical composition
comparisons of the marked-map pseudofunctor included. -/
@[blueprint "def.stack_layer.users.degree_substack.finite_type_model_comparison"]
theorem common_finite_type_refinement
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A] :
    let U : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    ∀ xi : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op U)),
      ∀ (m₀ m₁ : FiniteTypeModelData sY n U xi),
        ∃ (T₂ : Over (Spec (.of R))),
          (LocallyOfFiniteType T₂.hom ∧ QuasiCompact T₂.hom) ∧
          ∃ (g₀ : T₂ ⟶ m₀.T) (g₁ : T₂ ⟶ m₁.T) (ψ : U ⟶ T₂),
            ∃ (h₀ : ψ ≫ g₀ = m₀.phi) (h₁ : ψ ≫ g₁ = m₁.phi),
            ∃ (ε : ((markedMapSlicePseudofunctor sY n).map g₀.op.toLoc).toFunctor.obj m₀.eta ≅
                ((markedMapSlicePseudofunctor sY n).map g₁.op.toLoc).toFunctor.obj m₁.eta),
              have c₀ : g₀.op.toLoc ≫ ψ.op.toLoc = (ψ ≫ g₀).op.toLoc := rfl
              have c₁ : g₁.op.toLoc ≫ ψ.op.toLoc = (ψ ≫ g₁).op.toLoc := rfl
              ((markedMapSlicePseudofunctor sY n).map ψ.op.toLoc).toFunctor.mapIso ε =
                asIso (((markedMapSlicePseudofunctor sY n).mapComp g₀.op.toLoc ψ.op.toLoc).symm.hom.toNatTrans.app m₀.eta) ≪≫
                  eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj m₀.eta) c₀) ≪≫
                  eqToIso (congrArg (fun (q : U ⟶ m₀.T) => ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj m₀.eta) h₀) ≪≫
                  m₀.theta ≪≫ m₁.theta.symm ≪≫
                  eqToIso (congrArg (fun (q : U ⟶ m₁.T) => ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj m₁.eta) h₁).symm ≪≫
                  eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj m₁.eta) c₁.symm) ≪≫
                  asIso (((markedMapSlicePseudofunctor sY n).mapComp g₁.op.toLoc ψ.op.toLoc).hom.toNatTrans.app m₁.eta) := by
  intro U xi m₀ m₁
  obtain ⟨B₀, hB₀, f₀, hf₀⟩ :=
    spec_map_factors_fg_subalgebra R A m₀.T m₀.finiteType.1 m₀.phi
  obtain ⟨B₁, hB₁, f₁, hf₁⟩ :=
    spec_map_factors_fg_subalgebra R A m₁.T m₁.finiteType.1 m₁.phi
  have hlft : LocallyOfFiniteType sY := inferInstance
  let V : Subalgebra R A → Over (Spec (.of R)) :=
    fun B => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  let ι : ∀ B : Subalgebra R A, U ⟶ V B := fun B =>
    Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
      (by simp only [U, V, Over.mk_hom, ← Spec.map_comp]; rfl)
  let inc : ∀ {B C : Subalgebra R A}, B ≤ C → (V C ⟶ V B) := fun h =>
    Over.homMk (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom))
      (by simp only [V, Over.mk_hom, ← Spec.map_comp]; rfl)
  have hι : ∀ {B C : Subalgebra R A} (h : B ≤ C), ι C ≫ inc h = ι B := by
    intro B C h
    apply Over.OverMorphism.ext
    simp only [ι, inc, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
    rfl
  have e₀ : ι (B₀ ⊔ B₁) ≫ (inc le_sup_left ≫ f₀) = m₀.phi := by
    rw [← Category.assoc, hι]; exact hf₀
  have e₁ : ι (B₀ ⊔ B₁) ≫ (inc le_sup_right ≫ f₁) = m₁.phi := by
    rw [← Category.assoc, hι]; exact hf₁
  obtain ⟨A₁, hA₁, hle, p₀, p₁, ε, hε⟩ :=
    marked_map_comparison_descends R Y sY n A (B₀ ⊔ B₁) (hB₀.sup hB₁) m₀.T m₁.T m₀.eta m₁.eta
      m₀.phi m₁.phi (inc le_sup_left ≫ f₀) (inc le_sup_right ≫ f₁) e₀ e₁
      (m₀.theta ≪≫ m₁.theta.symm)
  have hft : Algebra.FiniteType R A₁ := (Subalgebra.fg_iff_finiteType A₁).1 hA₁
  refine ⟨V A₁, ⟨?_, ?_⟩, _, _, ι A₁, p₀, p₁, ε, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 hft)
  · change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))
    infer_instance
  · simp only [Iso.trans_assoc] at hε
    exact hε

end HodgeAtoms.Stack
