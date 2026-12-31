module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial_public.PolyG
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api

@[expose] public noncomputable section

open CategoryTheory Opposite HodgeAtoms
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

namespace PresheafCotangent

variable {C : Type u} [SmallCategory C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {φ : A ⟶ B}

local notation "Aug" => Over (Under.mk φ)

/-- The generator of a sum is the sum of the generators. -/
theorem generator_add (P : Aug) (U : Cᵒᵖ) (x y : P.left.right.obj U) :
    generator P U (x + y) = generator P U x + generator P U y := by
  unfold generator
  rw [map_add, map_add]
  rfl

/-- The Leibniz rule for generators, with scalars taken through the augmentation. -/
theorem generator_mul (P : Aug) (U : Cᵒᵖ) (x y : P.left.right.obj U) :
    generator P U (x * y) =
      P.hom.right.app U x • generator P U y + P.hom.right.app U y • generator P U x := by
  unfold generator
  rw [PresheafOfModulesOfCommRing.Derivation.d_mul, map_add, map_smul, map_smul]
  rfl

/-- The generator of a coefficient vanishes. -/
theorem generator_algebraMap (P : Aug) (U : Cᵒᵖ) (a : A.obj U) :
    generator P U (P.left.hom.app U a) = 0 := by
  unfold generator
  rw [Derivation'.d_app, map_zero]
  rfl

/-- A derivation of `B` gives a derivation of an augmented algebra through its augmentation. -/
def descDerivation (P : Aug) {M : PresheafOfModulesOfCommRing.{u} B} (D : Derivation' M φ) :
    PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := B ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).obj M) P.left.hom where
  d {U} := AddMonoidHom.mk' (fun x => D.d (P.hom.right.app U x)) (by
    intro x y
    rw [map_add, map_add]
    rfl)
  d_mul {U} x y := by
    change D.d (P.hom.right.app U (x * y)) =
      (P.hom.right.app U x) • D.d (P.hom.right.app U y) +
        (P.hom.right.app U y) • D.d (P.hom.right.app U x)
    rw [map_mul, PresheafOfModulesOfCommRing.Derivation.d_mul]
  d_app {U} a := by
    have hw := congrArg (fun m : A ⟶ B => m.app U a) (Under.w P.hom)
    change P.hom.right.app U (P.left.hom.app U a) = φ.app U a at hw
    change D.d (P.hom.right.app U (P.left.hom.app U a)) = 0
    rw [hw]
    exact Derivation'.d_app D a
  d_map {U V} f x := by
    have h := congrArg (fun m : P.left.right.obj U ⟶ B.obj V => m x) (P.hom.right.naturality f)
    change P.hom.right.app V (P.left.right.map f x) = B.map f (P.hom.right.app U x) at h
    change D.d (P.hom.right.app V (P.left.right.map f x)) = M.map f (D.d (P.hom.right.app U x))
    rw [h]
    exact PresheafOfModulesOfCommRing.Derivation.d_map D f _

/-- The map out of the augmented module of differentials induced by a derivation of `B`:
it sends the generator of `x` to the derivative of the augmentation of `x`. -/
def augmentedModuleDesc (P : Aug) {M : PresheafOfModulesOfCommRing.{u} B} (D : Derivation' M φ) :
    augmentedModule P ⟶ M :=
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _).symm
    ((isUniversal' P.left.hom).desc (descDerivation P D))

theorem augmentedModuleDesc_generator (P : Aug) {M : PresheafOfModulesOfCommRing.{u} B}
    (D : Derivation' M φ) (U : Cᵒᵖ) (x : P.left.right.obj U) :
    (augmentedModuleDesc P D).app U (generator P U x) = D.d (P.hom.right.app U x) := by
  have h := (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _ |>.apply_symm_apply
    ((isUniversal' P.left.hom).desc (descDerivation P D))
  change (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _
      (augmentedModuleDesc P D) =
    (isUniversal' P.left.hom).desc (descDerivation P D) at h
  rw [Adjunction.homEquiv_unit] at h
  have h₁ := congrArg (fun f => f.app U ((derivation' P.left.hom).d x)) h
  have h₂ := PresheafOfModulesOfCommRing.Derivation.congr_d
    ((isUniversal' P.left.hom).fac (descDerivation P D)) x
  exact h₁.trans h₂

/-- The induced maps are compatible with maps of augmented algebras. -/
theorem augmentedModuleMap_comp_desc {P Q : Aug} (k : P ⟶ Q)
    {M : PresheafOfModulesOfCommRing.{u} B} (D : Derivation' M φ) :
    augmentedModuleMap k ≫ augmentedModuleDesc Q D = augmentedModuleDesc P D := by
  apply augmentedModule_hom_ext P
  intro U x
  have hw := congrArg (fun a : P.left ⟶ Under.mk φ => a.right.app U x) (Over.w k)
  change Q.hom.right.app U (k.left.right.app U x) = P.hom.right.app U x at hw
  change (augmentedModuleDesc Q D).app U ((augmentedModuleMap k).app U (generator P U x)) = _
  rw [augmentedModuleMap_generator, augmentedModuleDesc_generator, augmentedModuleDesc_generator, hw]

end PresheafCotangent


section

variable {C : Type u} [SmallCategory C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (ψ : A ⟶ B)

/-- The degree-zero augmentation of the polynomial resolution is the comonad counit. -/
theorem presheafCotangentAugmentedStages_zero_hom :
    ((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk 0))).hom =
      (PolyG A).ε.app (Under.mk ψ) :=
  Comonad.simplicialResolutionAugmentation_app_zero _ _

/-- The counit of the polynomial comonad evaluates each variable to itself. -/
theorem polyG_counit_X (Y : Under A) (V : Cᵒᵖ) (x : Y.right.obj V) :
    ((PolyG A).ε.app Y).right.app V (MvPolynomial.X x) = x := by
  have h1 : ((PolyG A).ε.app Y).right.app V (MvPolynomial.X x) =
      ((PresheafPolynomial.homEquiv A ((PolyR A).obj Y) Y) ((PolyG A).ε.app Y)).app V x := rfl
  rw [h1, Adjunction.toComonad_ε, Adjunction.adjunctionOfEquivLeft_counit_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- The polynomial comonad on a map renames each variable. -/
theorem polyG_map_X {Y Z : Under A} (k : Y ⟶ Z) (V : Cᵒᵖ) (x : Y.right.obj V) :
    ((PolyG A).map k).right.app V (MvPolynomial.X x) = MvPolynomial.X (k.right.app V x) := by
  have h1 : ((PolyG A).map k).right.app V (MvPolynomial.X x) =
      ((PresheafPolynomial.homEquiv A ((PolyR A).obj Y) ((PolyG A).obj Z)) ((PolyG A).map k)).app V x :=
    rfl
  rw [h1]
  change ((PresheafPolynomial.homEquiv A ((PolyR A).obj Y) ((PolyG A).obj Z))
    ((PolyL A).map ((PolyR A).map k))).app V x = _
  rw [Adjunction.leftAdjointOfEquiv_map]
  change ((PresheafPolynomial.homEquiv A ((PolyR A).obj Y)
    (PresheafPolynomial.freeObj A ((PolyR A).obj Z)))
    ((PresheafPolynomial.homEquiv A ((PolyR A).obj Y)
      (PresheafPolynomial.freeObj A ((PolyR A).obj Z))).symm ((PolyR A).map k ≫
        (PresheafPolynomial.homEquiv A ((PolyR A).obj Z)
          (PresheafPolynomial.freeObj A ((PolyR A).obj Z))) (𝟙 _)))).app V x = _
  simp only [Equiv.apply_symm_apply]
  rfl

/-- The degree-zero augmentation sends the variable of `x` to `x`. -/
theorem presheafCotangentAugmentedStages_zero_hom_X (V : Cᵒᵖ) (x : B.obj V) :
    ((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk 0))).hom.right.app V
      (MvPolynomial.X x) = x := by
  rw [presheafCotangentAugmentedStages_zero_hom]
  exact polyG_counit_X (Under.mk ψ) V x

/-- The face `d₀` from degree one to degree zero evaluates the outer variables. -/
theorem presheafCotangentAugmentedStages_δ_zero_X (V : Cᵒᵖ)
    (p : ((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk 0))).left.right.obj V) :
    ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (0 : Fin 2)).op).left.right.app V
      (MvPolynomial.X p) = p := by
  have h1 : ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (0 : Fin 2)).op).left =
      ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ 0 := rfl
  have h2 : ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ (0 : Fin 2) =
      ((PolyG A).resolutionFace 1 0).app (Under.mk ψ) :=
    Comonad.simplicialResolution_δ _ _ _
  rw [h1, h2, Comonad.resolutionFace_zero_app]
  exact polyG_counit_X _ V p

/-- The face `d₁` from degree one to degree zero applies the augmentation inside variables. -/
theorem presheafCotangentAugmentedStages_δ_one_X (V : Cᵒᵖ)
    (p : ((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk 0))).left.right.obj V) :
    ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (1 : Fin 2)).op).left.right.app V
      (MvPolynomial.X p) = MvPolynomial.X
        (((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk 0))).hom.right.app V p) := by
  have h1 : ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (1 : Fin 2)).op).left =
      ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ 1 := rfl
  have h2 : ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ (1 : Fin 2) =
      ((PolyG A).resolutionFace 1 1).app (Under.mk ψ) :=
    Comonad.simplicialResolution_δ _ _ _
  have h3 : ((PolyG A).resolutionFace 1 1).app (Under.mk ψ) =
      (PolyG A).map ((PolyG A).ε.app (Under.mk ψ)) := by
    have h := Comonad.resolutionFace_succ_app (PolyG A) 0 0 (Under.mk ψ)
    rw [Comonad.resolutionFace_zero_app] at h
    exact h
  rw [h1, h2, h3, presheafCotangentAugmentedStages_zero_hom]
  exact polyG_map_X _ V p

end

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)

local notation "Simp" φ:arg => cotangentSimplicialModuleOfSheafMap φ
local notation "Poly" φ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages (Sheaf.homEquiv φ)) (op (SimplexCategory.mk n))
set_option quotPrecheck false in
local notation "Adj" => PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)

/-- The degree-zero augmentation of the sheafified cotangent module to the relative
differential sheaf: the generator of a polynomial section goes to the differential of
its augmentation. -/
def cotangentDegreeZeroAugmentationMap :
    (Simp φ).obj (op (SimplexCategory.mk 0)) ⟶ (sheafDifferentialPair φ).1 :=
  ((Adj).homEquiv _ (sheafDifferentialPair φ).1).symm
    (PresheafCotangent.augmentedModuleDesc (Poly φ 0) (M := (sheafDifferentialPair φ).1.val)
      (sheafDifferentialPair φ).2)

theorem cotangentDegreeZeroAugmentationMap_generator (V : C)
    (p : (Poly φ 0).left.right.obj (op V)) :
    (cotangentDegreeZeroAugmentationMap φ).val.app (op V) (cotangentSheafGenerator φ 0 V p) =
      (sheafDifferentialPair φ).2.d ((Poly φ 0).hom.right.app (op V) p) := by
  have h := ((Adj).homEquiv _ (sheafDifferentialPair φ).1).apply_symm_apply
    (PresheafCotangent.augmentedModuleDesc (Poly φ 0) (M := (sheafDifferentialPair φ).1.val)
      (sheafDifferentialPair φ).2)
  rw [Adjunction.homEquiv_unit] at h
  have h₁ := congrArg (fun f => f.app (op V) (PresheafCotangent.generator (Poly φ 0) (op V) p)) h
  have e : cotangentSheafGenerator φ 0 V p =
      ((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ 0))).app (op V)
        (PresheafCotangent.generator (Poly φ 0) (op V) p) :=
    cotangentSheafGenerator_eq φ 0 V p
  rw [e]
  exact h₁.trans (PresheafCotangent.augmentedModuleDesc_generator _ _ _ _)

/-- Maps out of the degree-zero sheafified cotangent module agree once they agree on the
generators of the variables. -/
theorem cotangentDegreeZero_hom_ext {N : SheafOfModules.{w} (ringCatSheaf B)}
    {f g : (Simp φ).obj (op (SimplexCategory.mk 0)) ⟶ N}
    (h : ∀ (V : C) (x : B.obj.obj (op V)),
      f.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) =
        g.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x))) : f = g := by
  apply ((Adj).homEquiv _ _).injective
  apply PresheafCotangent.augmentedModule_hom_ext (Poly φ 0)
  intro V p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : (MvPolynomial.C a : (Poly φ 0).left.right.obj V) = (Poly φ 0).left.hom.app V a := rfl
    rw [e, PresheafCotangent.generator_algebraMap, map_zero, map_zero]
  | add p q hp hq =>
    erw [PresheafCotangent.generator_add, map_add, map_add, hp, hq]
  | mul_X p x hp =>
    erw [PresheafCotangent.generator_mul, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hp]
    have hx : ((Adj).homEquiv _ _ f).app V
          (PresheafCotangent.generator (Poly φ 0) V (MvPolynomial.X x)) =
        ((Adj).homEquiv _ _ g).app V
          (PresheafCotangent.generator (Poly φ 0) V (MvPolynomial.X x)) := by
      have e : cotangentSheafGenerator φ 0 V.unop (MvPolynomial.X x) =
          ((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ 0))).app V
            (PresheafCotangent.generator (Poly φ 0) V (MvPolynomial.X x)) :=
        cotangentSheafGenerator_eq φ 0 V.unop _
      have h2 := h V.unop x
      rw [e] at h2
      exact h2
    erw [hx]
    rfl

/-- Both degree-one faces followed by the augmentation give the same map. -/
theorem cotangentDegreeZeroAugmentationMap_δ (i : Fin 2) :
    (Simp φ).δ i ≫ cotangentDegreeZeroAugmentationMap φ =
      ((Adj).homEquiv _ (sheafDifferentialPair φ).1).symm
        (PresheafCotangent.augmentedModuleDesc (Poly φ 1) (M := (sheafDifferentialPair φ).1.val)
          (sheafDifferentialPair φ).2) := by
  change (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).map
      (PresheafCotangent.augmentedModuleMap
        ((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map (SimplexCategory.δ i).op)) ≫
      ((Adj).homEquiv _ (sheafDifferentialPair φ).1).symm
        (PresheafCotangent.augmentedModuleDesc (Poly φ 0) (M := (sheafDifferentialPair φ).1.val)
          (sheafDifferentialPair φ).2) = _
  refine ((Adj).homEquiv_naturality_left_symm _ _).symm.trans ?_
  congr 1
  exact PresheafCotangent.augmentedModuleMap_comp_desc _ _

/-- The augmentation is a cokernel of the two degree-one faces: a map out of the degree-zero
module that equalizes them factors through the relative differential sheaf. -/
theorem cotangentDegreeZeroAugmentationMap_desc {N : SheafOfModules.{w} (ringCatSheaf B)}
    (h : (Simp φ).obj (op (SimplexCategory.mk 0)) ⟶ N)
    (hh : (Simp φ).δ 0 ≫ h = (Simp φ).δ 1 ≫ h) :
    ∃ l : (sheafDifferentialPair φ).1 ⟶ N, cotangentDegreeZeroAugmentationMap φ ≫ l = h := by
  let P := Poly φ 0
  have hε : ∀ (V : Cᵒᵖ) (x : B.obj.obj V), P.hom.right.app V (MvPolynomial.X x) = x :=
    presheafCotangentAugmentedStages_zero_hom_X _
  have rel : ∀ (V : C) (p : P.left.right.obj (op V)),
      ((Adj).homEquiv _ _ h).app (op V) (PresheafCotangent.generator P (op V) p) =
        ((Adj).homEquiv _ _ h).app (op V)
          (PresheafCotangent.generator P (op V) (MvPolynomial.X (P.hom.right.app (op V) p))) := by
    intro V p
    have e := congrArg (fun k => k.val.app (op V) (cotangentSheafGenerator φ 1 V (MvPolynomial.X p))) hh
    change h.val.app (op V) (((Simp φ).map (SimplexCategory.δ (0 : Fin 2)).op).val.app (op V)
        (cotangentSheafGenerator φ 1 V (MvPolynomial.X p))) =
      h.val.app (op V) (((Simp φ).map (SimplexCategory.δ (1 : Fin 2)).op).val.app (op V)
        (cotangentSheafGenerator φ 1 V (MvPolynomial.X p))) at e
    have e0 := cotangentSheafGenerator_map φ (n := 1) (m := 0) (SimplexCategory.δ (0 : Fin 2)).op V
      (MvPolynomial.X p)
    have e1 := cotangentSheafGenerator_map φ (n := 1) (m := 0) (SimplexCategory.δ (1 : Fin 2)).op V
      (MvPolynomial.X p)
    rw [presheafCotangentAugmentedStages_δ_zero_X] at e0
    rw [presheafCotangentAugmentedStages_δ_one_X] at e1
    have ep : cotangentSheafGenerator φ 0 V p =
        ((Adj).unit.app (PresheafCotangent.augmentedModule P)).app (op V)
          (PresheafCotangent.generator P (op V) p) :=
      cotangentSheafGenerator_eq φ 0 V p
    have epX : cotangentSheafGenerator φ 0 V
          (MvPolynomial.X (P.hom.right.app (op V) p)) =
        ((Adj).unit.app (PresheafCotangent.augmentedModule P)).app (op V)
          (PresheafCotangent.generator P (op V)
            (MvPolynomial.X (P.hom.right.app (op V) p))) :=
      cotangentSheafGenerator_eq φ 0 V _
    show h.val.app (op V)
        (((Adj).unit.app (PresheafCotangent.augmentedModule P)).app (op V)
          (PresheafCotangent.generator P (op V) p)) =
      h.val.app (op V)
        (((Adj).unit.app (PresheafCotangent.augmentedModule P)).app (op V)
          (PresheafCotangent.generator P (op V)
            (MvPolynomial.X (P.hom.right.app (op V) p))))
    rw [← ep, ← epX]
    exact (congrArg (h.val.app (op V)) e0).symm.trans (e.trans (congrArg (h.val.app (op V)) e1))
  have relOp : ∀ (V : Cᵒᵖ) (p : P.left.right.obj V),
      ((Adj).homEquiv _ _ h).app V (PresheafCotangent.generator P V p) =
        ((Adj).homEquiv _ _ h).app V
          (PresheafCotangent.generator P V (MvPolynomial.X (P.hom.right.app V p))) :=
    fun V p => rel V.unop p
  let D' : Derivation' N.val φ.hom :=
    { d := fun {V} => AddMonoidHom.mk'
        (fun x => ((Adj).homEquiv _ _ h).app V
          (PresheafCotangent.generator P V (MvPolynomial.X x))) (by
        intro x y
        have r := relOp V (MvPolynomial.X x + MvPolynomial.X y)
        erw [map_add, hε, hε, PresheafCotangent.generator_add, map_add] at r
        exact r.symm)
      d_mul := by
        intro V a b
        have r := relOp V (MvPolynomial.X a * MvPolynomial.X b)
        erw [map_mul, hε, hε, PresheafCotangent.generator_mul, map_add, map_smul, map_smul, hε,
          hε] at r
        exact r.symm
      d_app := by
        intro V a
        have hw := congrArg (fun m : A.obj ⟶ B.obj => m.app V a) (Under.w P.hom)
        change P.hom.right.app V (P.left.hom.app V a) = φ.hom.app V a at hw
        have r := relOp V (P.left.hom.app V a)
        erw [hw, PresheafCotangent.generator_algebraMap, map_zero] at r
        exact r.symm
      d_map := by
        intro V W f x
        have hn := congrArg (fun m : P.left.right.obj V ⟶ B.obj.obj W => m (MvPolynomial.X x))
          (P.hom.right.naturality f)
        change P.hom.right.app W (P.left.right.map f (MvPolynomial.X x)) =
          B.obj.map f (P.hom.right.app V (MvPolynomial.X x)) at hn
        have r := relOp W (P.left.right.map f (MvPolynomial.X x))
        erw [hn, hε, PresheafCotangent.generator_map, PresheafOfModules.naturality_apply] at r
        exact r.symm }
  obtain ⟨l, hl⟩ := (sheafDifferentialPair_universal φ N).2 D'
  refine ⟨l, cotangentDegreeZero_hom_ext φ ?_⟩
  intro V x
  have h1 := PresheafOfModulesOfCommRing.Derivation.congr_d hl (X := op V) x
  rw [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply] at h1
  have h2 := cotangentDegreeZeroAugmentationMap_generator φ V (MvPolynomial.X x)
  erw [hε] at h2
  have e : cotangentSheafGenerator φ 0 V (MvPolynomial.X x) =
      ((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ 0))).app (op V)
        (PresheafCotangent.generator (Poly φ 0) (op V) (MvPolynomial.X x)) :=
    cotangentSheafGenerator_eq φ 0 V _
  have h2u := congrArg ((cotangentDegreeZeroAugmentationMap φ).val.app (op V)) e
  rw [e]
  exact (congrArg (l.val.app (op V)) h2u.symm).trans
    ((congrArg (l.val.app (op V)) h2).trans h1)


/-- The degree-zero augmentation is an epimorphism: maps out of the relative differential
sheaf are determined by their values on differentials. -/
theorem cotangentDegreeZeroAugmentationMap_epi : Epi (cotangentDegreeZeroAugmentationMap φ) := by
  constructor
  intro N g₁ g₂ hg
  apply (sheafDifferentialPair_universal φ N).1
  ext ⟨X⟩ b
  have h2 := cotangentDegreeZeroAugmentationMap_generator φ X (MvPolynomial.X b)
  erw [presheafCotangentAugmentedStages_zero_hom_X] at h2
  have h3 := congrArg (fun k => k.val.app (op X) (cotangentSheafGenerator φ 0 X (MvPolynomial.X b))) hg
  change g₁.val.app (op X) ((cotangentDegreeZeroAugmentationMap φ).val.app (op X)
      (cotangentSheafGenerator φ 0 X (MvPolynomial.X b))) =
    g₂.val.app (op X) ((cotangentDegreeZeroAugmentationMap φ).val.app (op X)
      (cotangentSheafGenerator φ 0 X (MvPolynomial.X b))) at h3
  exact (congrArg (g₁.val.app (op X)) h2).symm.trans (h3.trans (congrArg (g₂.val.app (op X)) h2))

end

end HodgeAtoms.Stack
