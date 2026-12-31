module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.unit_eval.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api

public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The scalar action of an endomorphism of the monoidal unit on an object, written through
the left unitor. This is a pure transparent abbreviation for that standard expression. -/
abbrev unitScalar {C : Type*} [Category* C] [MonoidalCategory C]
    (σ : 𝟙_ C ⟶ 𝟙_ C) (N : C) : N ⟶ N :=
  (λ_ N).inv ≫ (σ ▷ N) ≫ (λ_ N).hom

/-- Naturality of left-unitor scalar actions. -/
theorem unitScalar_naturality {C : Type*} [Category* C] [MonoidalCategory C]
    (σ : 𝟙_ C ⟶ 𝟙_ C) {N M : C} (f : N ⟶ M) :
    unitScalar σ N ≫ f = f ≫ unitScalar σ M :=
  unit_action_naturality σ f

/-- Composition of left-unitor scalar actions is the action of the composite unit
endomorphism. -/
theorem leftUnitorScalar_comp {C : Type*} [Category* C] [MonoidalCategory C]
    (σ τ : 𝟙_ C ⟶ 𝟙_ C) (N : C) :
    unitScalar σ N ≫ unitScalar τ N = unitScalar (σ ≫ τ) N := by
  simp only [unitScalar, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

/-- The identity endomorphism of the unit acts by the identity scalar. -/
theorem unitScalar_id {C : Type*} [Category* C] [MonoidalCategory C]
    (N : C) :
    unitScalar (𝟙 (𝟙_ C)) N = 𝟙 N := by
  simp only [unitScalar, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- A pair of mutually inverse unit endomorphisms induces a natural automorphism of the
identity functor by left-unitor scalar multiplication. -/
noncomputable def unitScalarNatIso {C : Type*} [Category* C] [MonoidalCategory C]
    (σ σ' : 𝟙_ C ⟶ 𝟙_ C)
    (h : σ ≫ σ' = 𝟙 (𝟙_ C)) (h' : σ' ≫ σ = 𝟙 (𝟙_ C)) :
    𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun N => { hom := unitScalar σ N
                inv := unitScalar σ' N
                hom_inv_id := by
                  change unitScalar σ N ≫ unitScalar σ' N = 𝟙 N
                  rw [leftUnitorScalar_comp σ σ' N, h, unitScalar_id]
                inv_hom_id := by
                  change unitScalar σ' N ≫ unitScalar σ N = 𝟙 N
                  rw [leftUnitorScalar_comp σ' σ N, h', unitScalar_id] })
    (fun f => by
      change f ≫ unitScalar σ _ = unitScalar σ _ ≫ f
      exact (unitScalar_naturality σ f).symm)

/-- The forward component of `unitScalarNatIso` is the left-unitor scalar action. -/
@[simp]
theorem unitScalarNatIso_hom_app {C : Type*} [Category* C] [MonoidalCategory C]
    (σ σ' : 𝟙_ C ⟶ 𝟙_ C)
    (h : σ ≫ σ' = 𝟙 (𝟙_ C)) (h' : σ' ≫ σ = 𝟙 (𝟙_ C)) (N : C) :
    (unitScalarNatIso σ σ' h h').hom.app N = unitScalar σ N := by
  rfl

/-- The Laurent monomial of opposite exponent is the multiplicative inverse of the monomial
of that exponent. -/
theorem splitTorusMonomial_mul_neg (S : Scheme.{u}) {r : ℕ} (χ : Fin r → ℤ) :
    splitTorusMonomial S χ * splitTorusMonomial S (-χ) = 1 := by
  let R₀ := ULift.{u} ℤ
  let idx := ULift.{u} (Fin r)
  let Λ := TauCeti.SplitTorus.characterGroup idx
  let R := CommRingCat.of (MonoidAlgebra R₀ Λ)
  let G₀ := TauCeti.SplitTorus.groupScheme R₀ idx
  let e : G₀.X.left ≅ Spec R :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left R₀ Λ)
  let m : (Fin r → ℤ) → R := fun ψ =>
    MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter (fun i : idx => ψ i.down)) 1
  have hm : (m χ : R) * (m (-χ) : R) = 1 := by
    dsimp [m]
    have hneg : (fun i : idx => -χ i.down) = -(fun i : idx => χ i.down) := rfl
    rw [hneg]
    exact TauCeti.SplitTorus.single_weightCharacter_mul_single_weightCharacter_neg
      (R := R₀) (σ := idx) (fun i : idx => χ i.down)
  unfold splitTorusMonomial
  dsimp only
  change (ConcreteCategory.hom (Scheme.Γ.map
      (pullback.fst G₀.X.hom (specULiftZIsTerminal.from S)).op))
      ((ConcreteCategory.hom (Scheme.Γ.map e.hom.op))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso R).inv) (m χ))) *
    (ConcreteCategory.hom (Scheme.Γ.map
      (pullback.fst G₀.X.hom (specULiftZIsTerminal.from S)).op))
      ((ConcreteCategory.hom (Scheme.Γ.map e.hom.op))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso R).inv) (m (-χ)))) = 1
  rw [← map_mul (ConcreteCategory.hom (Scheme.Γ.map
        (pullback.fst G₀.X.hom (specULiftZIsTerminal.from S)).op)),
    ← map_mul (ConcreteCategory.hom (Scheme.Γ.map e.hom.op)),
    ← map_mul (ConcreteCategory.hom (Scheme.ΓSpecIso R).inv), hm,
    map_one, map_one, map_one]

/-- The monomial endomorphisms of opposite exponents are mutually inverse. -/
theorem dmMonomialEndo_mul_neg {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R
      (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ) :
    dmMonomialEndo f χ ≫ dmMonomialEndo f (-χ) = 𝟙 _ ∧
    dmMonomialEndo f (-χ) ≫ dmMonomialEndo f χ = 𝟙 _ := by
  have hzero : dmMonomialEndo f 0 = 𝟙 _ := by
    apply dmMonomialEndo_eq_one_of_pullback f 0
    intro U j
    rw [splitTorusMonomial_zero_eq_one, map_one]
  have hpt₁ : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S 0) =
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ) *
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S (-χ)) := by
    intro U j
    rw [splitTorusMonomial_zero_eq_one, map_one]
    rw [← map_mul, splitTorusMonomial_mul_neg S χ, map_one]
  have hpt₂ : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S 0) =
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S (-χ)) *
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ) := by
    intro U j
    rw [splitTorusMonomial_zero_eq_one, map_one]
    rw [← map_mul, mul_comm (splitTorusMonomial S (-χ)) (splitTorusMonomial S χ),
      splitTorusMonomial_mul_neg S χ, map_one]
  constructor
  · rw [dmMonomialEndo_comp_of_pullback f f f χ (-χ) 0 hpt₁, hzero]
  · rw [dmMonomialEndo_comp_of_pullback f f f (-χ) χ 0 hpt₂, hzero]

/-- The underlying scheme morphism of a point of a scheme stack after postcomposition by a
scheme morphism. -/
theorem schemeStackMap_point_down_as {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : (schemeStack X).toSchPseudofunctor.obj V) :
    (((schemeStackMap φ).app V).toFunctor.obj z).down.as = z.down.as ≫ φ := by
  let eX := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj X) V.as
  have hz : z = eX.symm z.down.as := (eX.symm_apply_apply z).symm
  rw [hz]
  have happ := HodgeAtoms.Stack.schemeStackMap_app_obj_point φ (b := V.as)
    (ψ := z.down.as)
  have hres :
      ((schemeStackMap φ).app V).toFunctor.obj (eX.symm z.down.as) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Y) V.as).symm
          (z.down.as ≫ φ) := happ
  rw [hres]
  rfl

/-- Pulling back a monomial along the identity section of a split torus gives the identity
monomial endomorphism. -/
theorem dmMonomialEndo_vcomp_schemeStackMap_unit {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}} (toBase : StackInGroupoids.Hom R (schemeStack S))
    (χ : Fin r → ℤ) :
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp toBase
      (schemeStackMap ((Over.forget S).map
        (CategoryTheory.MonObj.one (X := (splitTorusOver S (ULift.{u} (Fin r))).X))))) χ =
      𝟙 _ := by
  let V := splitTorusOver S (ULift.{u} (Fin r))
  let unitSec := (Over.forget S).map (CategoryTheory.MonObj.one (X := V.X))
  apply dmMonomialEndo_eq_one_of_pullback
    (Pseudofunctor.StrongTrans.vcomp toBase (schemeStackMap unitSec)) χ
  intro U j
  let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
  let z := (toBase.app ⟨j.1⟩).toFunctor.obj x
  have hobj :
      (((Pseudofunctor.StrongTrans.vcomp toBase (schemeStackMap unitSec)).app ⟨j.1⟩).toFunctor.obj x) =
        ((schemeStackMap unitSec).app ⟨j.1⟩).toFunctor.obj z := rfl
  rw [hobj]
  have hpt :
      (((schemeStackMap unitSec).app ⟨j.1⟩).toFunctor.obj z).down.as =
        z.down.as ≫ unitSec :=
    schemeStackMap_point_down_as unitSec ⟨j.1⟩ z
  rw [hpt, op_comp, Functor.map_comp]
  change (Scheme.Γ.map z.down.as.op) ((Scheme.Γ.map unitSec.op) (splitTorusMonomial S χ)) = 1
  rw [splitTorusMonomial_pullback_one S χ, map_one]

/-- Evaluating a composite stack morphism into a scheme stack on a point. -/
theorem vcomp_schemeStack_point {A B : StackInGroupoids.{u}} {X : Scheme.{u}}
    (F : StackInGroupoids.Hom A B) (G : StackInGroupoids.Hom B (schemeStack X))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.toSchPseudofunctor.obj V) :
    (((Pseudofunctor.StrongTrans.vcomp F G).app V).toFunctor.obj x).down.as =
      ((G.app V).toFunctor.obj ((F.app V).toFunctor.obj x)).down.as := by
  rfl

/-- For a group scheme action, the multiplication morphism on the stack square acts on points
by multiplication of the two group points. -/
theorem dmStackGroupAction_mulStack_point
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (a : DmStackGroupAction (S := S) (G := G) X toBase)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (gSq (S := S) (G := G)).toSchPseudofunctor.obj V) :
    (((a.mulStack.app V).toFunctor.obj x).down.as) =
      (((groupSquareMultiplication (G := G)).app V).toFunctor.obj x).down.as := by
  let ψ : V.as.unop ⟶ (Over.forget S).obj (G ⊗ G) :=
    (Over.forget S).map (groupSquarePoint G V x)
  let y : (overStack (S := S) (G ⊗ G)).toSchPseudofunctor.obj V :=
    (Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj ((Over.forget S).obj (G ⊗ G))) V.as).symm ψ
  have hy_down : y.down.as = ψ := rfl
  let a0 : V.as.unop ⟶ S := x.fst.down.as ≫ G.hom
  let g₁ : Over.mk a0 ⟶ G := Over.homMk x.fst.down.as rfl
  let g₂ : Over.mk a0 ⟶ G :=
    Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.hom).symm
  have hproj : ∀ (π : G ⊗ G ⟶ G),
      y.down.as ≫ (Over.forget S).map π = (groupSquarePoint G V x ≫ π).left := by
    intro π
    rw [hy_down]
    rfl
  have hfst_lift : (groupSquarePoint G V x ≫ SemiCartesianMonoidalCategory.fst G G) = g₁ := by
    apply Over.OverMorphism.ext
    exact congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst _ _)
  have hsnd_lift : (groupSquarePoint G V x ≫ SemiCartesianMonoidalCategory.snd G G) = g₂ := by
    apply Over.OverMorphism.ext
    exact congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd _ _)
  have hfst_down :
      (((a.schemeProdCompare.app V).toFunctor.obj y).fst).down.as = x.fst.down.as := by
    have h := congrArg (fun τ : StackInGroupoids.Hom (overStack (S := S) (G ⊗ G))
        (schemeStack G.left) =>
      (((τ.app V).toFunctor.obj y).down.as)) a.schemeProdCompare_fst
    have hL :
        ((((Pseudofunctor.StrongTrans.vcomp a.schemeProdCompare
            (gSqFst (S := S) (G := G))).app V).toFunctor.obj y).down.as) =
          ((gSqFst.app V).toFunctor.obj
            ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as := by
      rfl
    have hR :
        (((overStackMap (SemiCartesianMonoidalCategory.fst G G)).app V).toFunctor.obj y).down.as =
          (groupSquarePoint G V x ≫ SemiCartesianMonoidalCategory.fst G G).left := by
      change (((schemeStackMap ((Over.forget S).map
        (SemiCartesianMonoidalCategory.fst G G))).app V).toFunctor.obj y).down.as = _
      rw [schemeStackMap_point_down_as]
      exact hproj (SemiCartesianMonoidalCategory.fst G G)
    have hgSqFst_apply :
        ((gSqFst.app V).toFunctor.obj
          ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as =
            (((a.schemeProdCompare.app V).toFunctor.obj y).fst).down.as := rfl
    rw [hfst_lift] at hR
    have h' : (((a.schemeProdCompare.app V).toFunctor.obj y).fst).down.as = g₁.left := by
      calc (((a.schemeProdCompare.app V).toFunctor.obj y).fst).down.as
          = ((gSqFst.app V).toFunctor.obj
              ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as := hgSqFst_apply.symm
        _ = (((overStackMap (SemiCartesianMonoidalCategory.fst G G)).app V).toFunctor.obj y).down.as :=
              hL.symm.trans h
        _ = g₁.left := hR
    exact h'.trans (by rfl)
  have hsnd_down :
      (((a.schemeProdCompare.app V).toFunctor.obj y).snd).down.as = x.snd.down.as := by
    have h := congrArg (fun τ : StackInGroupoids.Hom (overStack (S := S) (G ⊗ G))
        (schemeStack G.left) =>
      (((τ.app V).toFunctor.obj y).down.as)) a.schemeProdCompare_snd
    have hL :
        ((((Pseudofunctor.StrongTrans.vcomp a.schemeProdCompare
            (gSqSnd (S := S) (G := G))).app V).toFunctor.obj y).down.as) =
          ((gSqSnd.app V).toFunctor.obj
            ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as := by
      rfl
    have hR :
        (((overStackMap (SemiCartesianMonoidalCategory.snd G G)).app V).toFunctor.obj y).down.as =
          (groupSquarePoint G V x ≫ SemiCartesianMonoidalCategory.snd G G).left := by
      change (((schemeStackMap ((Over.forget S).map
        (SemiCartesianMonoidalCategory.snd G G))).app V).toFunctor.obj y).down.as = _
      rw [schemeStackMap_point_down_as]
      exact hproj (SemiCartesianMonoidalCategory.snd G G)
    have hgSqSnd_apply :
        ((gSqSnd.app V).toFunctor.obj
          ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as =
            (((a.schemeProdCompare.app V).toFunctor.obj y).snd).down.as := rfl
    rw [hsnd_lift] at hR
    have h' : (((a.schemeProdCompare.app V).toFunctor.obj y).snd).down.as = g₂.left := by
      calc (((a.schemeProdCompare.app V).toFunctor.obj y).snd).down.as
          = ((gSqSnd.app V).toFunctor.obj
              ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as := hgSqSnd_apply.symm
        _ = (((overStackMap (SemiCartesianMonoidalCategory.snd G G)).app V).toFunctor.obj y).down.as :=
              hL.symm.trans h
        _ = g₂.left := hR
    exact h'.trans (by rfl)
  have hfst_obj :
      ((a.schemeProdCompare.app V).toFunctor.obj y).fst = x.fst := by
    apply ULift.ext
    apply Discrete.ext
    exact hfst_down
  have hsnd_obj :
      ((a.schemeProdCompare.app V).toFunctor.obj y).snd = x.snd := by
    apply ULift.ext
    apply Discrete.ext
    exact hsnd_down
  have hsub : ∀ {u v : (schemeStack S).toSchPseudofunctor.obj V} (p q : u ⟶ v), p = q := by
    intro u v p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    exact congrArg _ (Subsingleton.elim p q)
  let hiso : (a.schemeProdCompare.app V).toFunctor.obj y ≅ x :=
    CategoricalPullback.mkIso (eqToIso hfst_obj) (eqToIso hsnd_obj) (hsub _ _)
  have hmap :
      ((a.mulStack.app V).toFunctor.obj
        ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as =
      ((a.mulStack.app V).toFunctor.obj x).down.as :=
    Pseudofunctor.ofPresheaf.eq_of_hom ((a.mulStack.app V).toFunctor.map hiso.hom)
  have hmono :
      ((a.mulStack.app V).toFunctor.obj
        ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as =
      (groupSquarePoint G V x ≫ μ[G]).left := by
    have h := congrArg (fun τ : StackInGroupoids.Hom (overStack (S := S) (G ⊗ G))
        (schemeStack G.left) =>
      (((τ.app V).toFunctor.obj y).down.as)) a.mulStack_eq_monoidal
    have hL :
        ((((Pseudofunctor.StrongTrans.vcomp a.schemeProdCompare a.mulStack).app V).toFunctor.obj y).down.as) =
          ((a.mulStack.app V).toFunctor.obj
            ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as := by
      rfl
    have hR :
        (((overStackMap (μ[G])).app V).toFunctor.obj y).down.as =
          (groupSquarePoint G V x ≫ μ[G]).left := by
      change (((schemeStackMap ((Over.forget S).map (μ[G]))).app V).toFunctor.obj y).down.as = _
      rw [schemeStackMap_point_down_as]
      exact hproj (μ[G])
    exact hL.symm.trans (h.trans hR)
  have hμ :
      (groupSquarePoint G V x ≫ μ[G]).left =
        (CartesianMonoidalCategory.lift g₁ g₂ ≫ μ[G]).left := by
    refine congrArg (fun k : Over.mk a0 ⟶ G ⊗ G => (k ≫ μ[G]).left) ?_
    exact congrArg₂ CartesianMonoidalCategory.lift
      (Over.OverMorphism.ext rfl) (Over.OverMorphism.ext rfl)
  have hprod :
      (((groupSquareMultiplication (G := G)).app V).toFunctor.obj x).down.as =
        (g₁ * g₂).left :=
    groupSquareMultiplication_point G V x g₁ g₂ rfl rfl
  calc (((a.mulStack.app V).toFunctor.obj x).down.as)
      = ((a.mulStack.app V).toFunctor.obj
          ((a.schemeProdCompare.app V).toFunctor.obj y)).down.as := hmap.symm
    _ = (groupSquarePoint G V x ≫ μ[G]).left := hmono
    _ = (CartesianMonoidalCategory.lift g₁ g₂ ≫ μ[G]).left := hμ
    _ = (g₁ * g₂).left := by rfl
    _ = (((groupSquareMultiplication (G := G)).app V).toFunctor.obj x).down.as := hprod.symm

end HodgeAtoms
