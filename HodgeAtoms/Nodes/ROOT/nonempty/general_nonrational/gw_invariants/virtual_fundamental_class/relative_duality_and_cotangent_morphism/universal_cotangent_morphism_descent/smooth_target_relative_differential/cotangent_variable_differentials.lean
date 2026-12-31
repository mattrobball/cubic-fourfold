module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial_public.PolyG
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution.api
import StacksFrontier.CategoryTheory.Sites.Modules.PolynomialPresheafDerivations
import StacksFrontier.CategoryTheory.Sites.Modules.PolynomialPresheafSections

public noncomputable section
open CategoryTheory Opposite PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Sites.FreeAlgebra
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialDerivationsOnVariables (A : Sheaf J CommRingCat.{w})
    (E : Cᵒᵖ ⥤ Type w) (N : PresheafOfModulesOfCommRing.{w} (polynomial A.obj E)) :
    ∃ e : Derivation' N (freeObj A.obj E).hom ≃ (E ⟶ N.presheaf ⋙ forget AddCommGrpCat.{w}),
      ∀ (d : Derivation' N (freeObj A.obj E).hom) (V : Cᵒᵖ) (x : E.obj V),
        (e d).app V x = d.d (MvPolynomial.X x) := by
  let P := polynomial A.obj E
  let Q := polynomialPresheaf J A E
  let F (d : Derivation' N (freeObj A.obj E).hom) : E ⟶ N.presheaf ⋙ forget AddCommGrpCat.{w} :=
    { app V := ↾(fun x => d.d (MvPolynomial.X x))
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro x
        exact (congrArg (fun y : P.obj V => d.d y)
          ((polynomial_map_generators A.obj E i).2 x).symm).trans
            (d.d_map i (MvPolynomial.X x)) }
  have inj : Function.Injective F := by
    intro d d' h
    have hX (U : Cᵒᵖ) (x : E.obj U) : d.d (MvPolynomial.X x) = d'.d (MvPolynomial.X x) :=
      congrArg (fun k => k.app U x) h
    ext U x
    induction x using MvPolynomial.induction_on with
    | C r => exact (Derivation'.d_app d r).trans (Derivation'.d_app d' r).symm
    | add x y hx hy =>
      exact (map_add d.d x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add d'.d x y).symm)
    | mul_X x y hx =>
      refine (d.d_mul x (MvPolynomial.X y)).trans (Eq.trans ?_ (d'.d_mul x (MvPolynomial.X y)).symm)
      rw [hX U y, hx]
  have surj : Function.Surjective F := by
    intro f
    have hm {U V : Cᵒᵖ} (i : U ⟶ V) : Q.map i = P.map i := by
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext (σ := E.obj U) (R := A.obj.obj U)
      · intro r
        exact (polynomialPresheaf_map_C J A E i r).trans ((polynomial_map_generators A.obj E i).1 r).symm
      · intro x
        exact (polynomialPresheaf_map_X J A E i x).trans ((polynomial_map_generators A.obj E i).2 x).symm
    let q : Q ⟶ P :=
      { app U := 𝟙 (P.obj U)
        naturality := fun _ _ i => (Category.comp_id _).trans ((hm i).trans (Category.id_comp _).symm) }
    let N' := (PresheafOfModules.restrictScalars
      (Functor.whiskerRight q (forget₂ CommRingCat RingCat))).obj N
    obtain ⟨d, hd⟩ := Stacks.SheafOfModules.exists_derivation_polynomialPresheaf J A E N' f
    let d' : Derivation' N (freeObj A.obj E).hom :=
      Derivation'.mk (fun U => d.app U) (by
        intro U V i x
        exact (congrArg (fun y => (d.app V).d y) (ConcreteCategory.congr_hom (hm i).symm x)).trans
          (d.d_map i x))
    refine ⟨d', ?_⟩
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    exact hd U x
  exact ⟨Equiv.ofBijective F ⟨inj, surj⟩, fun _ _ _ => by rfl⟩

local notation "St" A:arg s:arg n:arg =>
  Under.right (Functor.obj (Comonad.resolutionStage (PolyG A) n) (Under.mk s))

set_option backward.isDefEq.respectTransparency false in
/-- Maps from a cotangent term are freely determined by the values at
the differentials of the variables in that degree. -/
@[blueprint "cotangent_variable_differentials"]
theorem cotangentVariableDifferentials
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (s : A ⟶ B) (n : ℕ)
    (M : SheafOfModules.{w} (ringCatSheaf B)) :
    let P := St A.obj s.hom n
    ∃ e : ((cotangentSimplicialModuleOfSheafMap s).obj (op (SimplexCategory.mk n)) ⟶ M) ≃
        (P ⋙ forget CommRingCat.{w} ⟶ M.val.presheaf ⋙ forget AddCommGrpCat.{w}),
      ∀ f (V : C) (x : P.obj (op V)),
        (e f).app (op V) x = f.val.app (op V) (cotangentSheafGenerator s n V (MvPolynomial.X x)) := by
  let P := St A.obj s.hom n
  let E := P ⋙ forget CommRingCat.{w}
  let L := (presheafCotangentAugmentedStages s.hom).obj (op (SimplexCategory.mk n))
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)
  let M₀ := (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf B).obj)).obj M.val
  let N := (PresheafOfModules.pushforward.{w} (F := 𝟭 C)
      (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
      (Functor.whiskerRight L.hom.right (forget₂ CommRingCat RingCat))).obj M₀
  obtain ⟨e, he⟩ := PresheafCotangent.augmentedModule_derivationEquiv L M₀
  obtain ⟨b, hb⟩ := polynomialDerivationsOnVariables A E N
  let h := adj.homEquiv (PresheafCotangent.augmentedModule L) M
  refine ⟨(h.trans e).trans b, ?_⟩
  intro f V x
  refine (hb (e (h f)) (op V) x).trans ?_
  refine (he (h f) (op V) (MvPolynomial.X x)).trans ?_
  exact congrArg (fun y => f.val.app (op V) y)
    (cotangentSheafGenerator_eq s n V (MvPolynomial.X x)).symm

end HodgeAtoms.Stack
