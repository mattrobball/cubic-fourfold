module

public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackModel
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import TauCeti.RingTheory.Kaehler.Basic
import HodgeAtoms.Nodes.Concepts.tower_tensor_differentials_injective

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}
  {X Y : SimplicialObject (PresheafOfModulesOfCommRing.{u} R.obj)}

/-- The tower cochain functor sends a map of simplicial presheaves of modules that is a
monomorphism in every simplicial degree to a monomorphism of cochain complexes of
sheaves of modules: sheafification preserves monomorphisms, the alternating face
complex has the given maps as components, and the extension by zero is a monomorphism
in negative degrees and zero elsewhere. -/
theorem towerCochainFunctor_map_mono (g : X ⟶ Y)
    (hg : ∀ n : ℕ, Mono (g.app (op (SimplexCategory.mk n)))) :
    Mono ((towerCochainFunctor R).map g) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : ∃ n : ℕ, i = -(n : ℤ)
  · obtain ⟨n, rfl⟩ := hi
    have := hg n
    have hmono : Mono ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        (g.app (op (SimplexCategory.mk n)))) := Functor.map_mono _ _
    have := hmono
    rw [show ((towerCochainFunctor R).map g) =
      (ComplexShape.embeddingDownNat.extendFunctor _).map
        ((AlgebraicTopology.alternatingFaceMapComplex _).map
          (((Functor.whiskeringRight _ _ _).obj
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))).map g)) from rfl]
    rw [ComplexShape.Embedding.extendFunctor_map,
      HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNat_f n)]
    have hf : (((AlgebraicTopology.alternatingFaceMapComplex _).map
        (((Functor.whiskeringRight _ _ _).obj
          (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))).map g)).f n) =
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (g.app (op (SimplexCategory.mk n))) :=
      AlgebraicTopology.alternatingFaceMapComplex_map_f _ _
    rw [hf]
    have mono_of_iso : ∀ {X' Y' : SheafOfModules.{u} (ringCatSheaf R)} (e : X' ≅ Y'),
        Mono e.hom := by
      intro X' Y' e
      refine ⟨fun {Z} g₁ g₂ h => ?_⟩
      have h' := congrArg (· ≫ e.inv) h
      simpa [CategoryTheory.Category.assoc] using h'
    have mono_of_iso_inv : ∀ {X' Y' : SheafOfModules.{u} (ringCatSheaf R)} (e : X' ≅ Y'),
        Mono e.inv := fun e => mono_of_iso e.symm
    exact CategoryTheory.mono_comp' (mono_of_iso _)
      (CategoryTheory.mono_comp' hmono (mono_of_iso_inv _))
  · have hz : Limits.IsZero (((towerCochainFunctor R).obj X).X i) := by
      have hobj : ((towerCochainFunctor R).obj X) =
          (((AlgebraicTopology.alternatingFaceMapComplex (SheafOfModules.{u} (ringCatSheaf R))).obj
            (((Functor.whiskeringRight _ _ _).obj
              (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))).obj X)).extend
            ComplexShape.embeddingDownNat) := rfl
      rw [hobj]
      apply HomologicalComplex.isZero_extend_X
      intro j hj
      apply hi
      exact ⟨j, by rw [ComplexShape.embeddingDownNat_f] at hj; exact hj.symm⟩
    exact ⟨fun g₁ g₂ _ => hz.eq_of_tgt g₁ g₂⟩


section UnitCompat
variable {D : Type u} [SmallCategory D] {A B : Dᵒᵖ ⥤ CommRingCat.{u}} {φ : A ⟶ B}

/-- The canonical iso from objectwise extension of scalars to the pullback sends a pure
tensor `1 ⊗ ω` to the unit of the pullback adjunction at `ω`. -/
private theorem extendScalarsIsoPullback_tmul_eq_unit (P : Over (Under.mk φ)) (U : Dᵒᵖ)
    (ω : ((relativeDifferentials' P.left.hom).obj U)) :
    ((Adjunction.leftAdjointUniq
        (Stacks.PullbackModel.extendScalarsAdjunction P.hom.right)
        (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
          (R := B ⋙ forget₂ CommRingCat RingCat.{u})
          (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
          (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat)))).hom.app
        (relativeDifferentials' P.left.hom)).app U
        (Stacks.PullbackModel.tmul (P.hom.right.app U).hom 1 ω) =
      ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
        (R := B ⋙ forget₂ CommRingCat RingCat.{u})
        (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).unit.app
        (relativeDifferentials' P.left.hom)).app U ω := by
  set adjE := Stacks.PullbackModel.extendScalarsAdjunction P.hom.right with hadjE
  set adjP := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
      (R := B ⋙ forget₂ CommRingCat RingCat.{u})
      (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
      (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat)) with hadjP
  have keyNat := Adjunction.unit_leftAdjointUniq_hom adjE adjP
  have key : adjE.homEquiv (relativeDifferentials' P.left.hom)
        (PresheafCotangent.augmentedModule P)
        ((Adjunction.leftAdjointUniq adjE adjP).hom.app
          (relativeDifferentials' P.left.hom)) =
      adjP.unit.app (relativeDifferentials' P.left.hom) := by
    rw [Adjunction.homEquiv_unit]
    exact congrArg (fun t => t.app _) keyNat
  have h := congrArg (fun t => t.app U ω) key
  rw [Stacks.PullbackModel.extendScalarsAdjunction_homEquiv_app_apply] at h
  exact h

end UnitCompat

section TowerStage
variable {D : Type u} [SmallCategory D] {A P C : Dᵒᵖ ⥤ CommRingCat.{u}}
  (a : A ⟶ P) (b : P ⟶ C) (U : Dᵒᵖ)

/-- At each simplicial stage and each point of the site, the map of augmented
differential modules of the tower resolution is a monomorphism: after identifying
the pullback with objectwise extension of scalars, it is the base-change map of
Kähler differentials for a polynomial stage, which is injective. -/
theorem towerDifferentialsMap_app_mono (n : ℕ) :
    Mono (((towerDifferentialsMap a b).app (op (SimplexCategory.mk n))).app U) := by
  let S := (towerStages a b).obj (op (SimplexCategory.mk n))
  let Pobj := (towerLeftAug a b).obj S
  let Qobj := (towerRightAug a b).obj S
  let k := (towerAugMap a b).app S
  let : Algebra (A.obj U) (Pobj.left.right.obj U) := (Pobj.left.hom.app U).hom.toAlgebra
  let : Algebra (Pobj.left.right.obj U) (Qobj.left.right.obj U) :=
    (k.left.right.app U).hom.toAlgebra
  let : Algebra (A.obj U) (Qobj.left.right.obj U) := (Qobj.left.hom.app U).hom.toAlgebra
  let : Algebra (Qobj.left.right.obj U) (C.obj U) := (Qobj.hom.right.app U).hom.toAlgebra
  let : Algebra (A.obj U) (C.obj U) := ((a ≫ b).app U).hom.toAlgebra
  let : Algebra (Pobj.left.right.obj U) (C.obj U) := (Pobj.hom.right.app U).hom.toAlgebra
  have : IsScalarTower (A.obj U) (Pobj.left.right.obj U) (Qobj.left.right.obj U) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (congrArg (fun m : A ⟶ Qobj.left.right => m.app U x) (Under.w k.left)).symm
  have : IsScalarTower (A.obj U) (Qobj.left.right.obj U) (C.obj U) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (congrArg (fun m : A ⟶ C => m.app U x) (Under.w Qobj.hom)).symm
  have : IsScalarTower (A.obj U) (Pobj.left.right.obj U) (C.obj U) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (congrArg (fun m : A ⟶ C => m.app U x) (Under.w Pobj.hom)).symm
  have hwQT : ∀ x : Pobj.left.right.obj U,
      (Qobj.hom.right.app U) ((k.left.right.app U) x) = (Pobj.hom.right.app U) x := by
    intro x
    have hw := congrArg (fun m : Pobj.left ⟶ Under.mk (a ≫ b) => m.right.app U x) (Over.w k)
    exact hw
  have : IsScalarTower (Pobj.left.right.obj U) (Qobj.left.right.obj U) (C.obj U) :=
    IsScalarTower.of_algebraMap_eq fun x => (hwQT x).symm
  have hfs : Algebra.FormallySmooth (Pobj.left.right.obj U) (Qobj.left.right.obj U) := by
    induction n with
    | zero =>
      apply Algebra.FormallySmooth.of_equiv
        (R := (Pobj.left.right.obj U)) (A := MvPolynomial (C.obj U) (Pobj.left.right.obj U))
      exact AlgEquiv.ofCommutes (RingEquiv.refl _) (fun x => rfl)
    | succ n ih =>
      apply Algebra.FormallySmooth.of_equiv
        (R := (Pobj.left.right.obj U))
        (A := MvPolynomial (((towerStages a b).obj (op (SimplexCategory.mk n))).left.right.right.obj U)
          (Pobj.left.right.obj U))
      exact AlgEquiv.ofCommutes (RingEquiv.refl _) (fun x => rfl)
  set UP := ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
      (R := C ⋙ forget₂ CommRingCat RingCat.{u})
      (S := Pobj.left.right ⋙ forget₂ CommRingCat RingCat.{u})
      (Functor.whiskerRight Pobj.hom.right (forget₂ CommRingCat RingCat))).unit.app
      (relativeDifferentials' Pobj.left.hom)).app U with hUP
  set UQ := ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
      (R := C ⋙ forget₂ CommRingCat RingCat.{u})
      (S := Qobj.left.right ⋙ forget₂ CommRingCat RingCat.{u})
      (Functor.whiskerRight Qobj.hom.right (forget₂ CommRingCat RingCat))).unit.app
      (relativeDifferentials' Qobj.left.hom)).app U with hUQ
  have hunitQ : ∀ ω : Ω[(Pobj.left.right.obj U)⁄(A.obj U)],
      (PresheafCotangent.augmentedModuleMap k).app U (UP ω) =
        UQ (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
          (Qobj.left.right.obj U) ω) := by
    intro ω
    induction ω using KaehlerDifferential.inductionOn with
    | D x =>
      have hmap : KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
          (Qobj.left.right.obj U) (KaehlerDifferential.D (A.obj U) (Pobj.left.right.obj U) x) =
          KaehlerDifferential.D (A.obj U) (Qobj.left.right.obj U) ((k.left.right.app U) x) :=
        KaehlerDifferential.map_D (A.obj U) (A.obj U) (Pobj.left.right.obj U) (Qobj.left.right.obj U) x
      rw [hmap]
      show (PresheafCotangent.augmentedModuleMap k).app U (PresheafCotangent.generator Pobj U x) =
        PresheafCotangent.generator Qobj U ((k.left.right.app U) x)
      exact PresheafCotangent.augmentedModuleMap_generator k U x
    | smul l ω ih =>
      let UPf : Ω[(Pobj.left.right.obj U)⁄(A.obj U)] → (PresheafCotangent.augmentedModule Pobj).obj U :=
        fun ω => UP ω
      let UQf : Ω[(Qobj.left.right.obj U)⁄(A.obj U)] → (PresheafCotangent.augmentedModule Qobj).obj U :=
        fun ω => UQ ω
      have e1 : UP (l • ω) = (Pobj.hom.right.app U l) • UPf ω := map_smul _ _ _
      have step1 : KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
            (Qobj.left.right.obj U) (l • ω) =
          (k.left.right.app U l) •
            (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
              (Qobj.left.right.obj U) ω) := map_smul _ _ _
      let : Module (Qobj.left.right.obj U) ((PresheafCotangent.augmentedModule Qobj).obj U) :=
        Module.compHom _ (Qobj.hom.right.app U).hom
      have hsmulQ : ∀ (y : Qobj.left.right.obj U) (z : (PresheafCotangent.augmentedModule Qobj).obj U),
          y • z = (Qobj.hom.right.app U) y • z := fun y z => rfl
      have step2 : UQ ((k.left.right.app U l) •
            (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
              (Qobj.left.right.obj U) ω)) =
          (Pobj.hom.right.app U l) •
            UQf (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
              (Qobj.left.right.obj U) ω) := by
        have h : UQ ((k.left.right.app U l) •
              (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
                (Qobj.left.right.obj U) ω)) =
            (k.left.right.app U l) •
              UQ (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
                (Qobj.left.right.obj U) ω) := map_smul _ _ _
        rw [h]
        exact (hsmulQ _ _).trans (congrArg (· • UQf (KaehlerDifferential.map (A.obj U) (A.obj U)
          (Pobj.left.right.obj U) (Qobj.left.right.obj U) ω)) (hwQT l))
      have e2 : UQ (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
            (Qobj.left.right.obj U) (l • ω)) =
          (Pobj.hom.right.app U l) •
            UQf (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
              (Qobj.left.right.obj U) ω) :=
        (congrArg UQ step1).trans step2
      rw [e1, e2, map_smul]
      rw [show (PresheafCotangent.augmentedModuleMap k).app U (UPf ω) =
          UQ (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
            (Qobj.left.right.obj U) ω) from ih]
    | add ω₁ ω₂ ih₁ ih₂ =>
      exact ((congrArg _ (map_add UP.hom ω₁ ω₂)).trans (map_add _ _ _)).trans
        ((congrArg₂ _ ih₁ ih₂).trans
          ((map_add UQ.hom _ _).symm.trans (congrArg UQ (map_add _ _ _).symm)))
  -- (c) Φext = candidate
  set adjEP := Stacks.PullbackModel.extendScalarsAdjunction Pobj.hom.right with hadjEP
  set adjEQ := Stacks.PullbackModel.extendScalarsAdjunction Qobj.hom.right with hadjEQ
  set adjPP := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
      (R := C ⋙ forget₂ CommRingCat RingCat.{u})
      (S := Pobj.left.right ⋙ forget₂ CommRingCat RingCat.{u})
      (Functor.whiskerRight Pobj.hom.right (forget₂ CommRingCat RingCat)) with hadjPP
  set adjPQ := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
      (R := C ⋙ forget₂ CommRingCat RingCat.{u})
      (S := Qobj.left.right ⋙ forget₂ CommRingCat RingCat.{u})
      (Functor.whiskerRight Qobj.hom.right (forget₂ CommRingCat RingCat)) with hadjPQ
  set eP := (Adjunction.leftAdjointUniq adjEP adjPP).app (relativeDifferentials' Pobj.left.hom) with heP
  set eQ := (Adjunction.leftAdjointUniq adjEQ adjPQ).app (relativeDifferentials' Qobj.left.hom) with heQ
  set Φext : ((Stacks.PullbackModel.extendScalars Pobj.hom.right).obj
        (relativeDifferentials' Pobj.left.hom)).obj U ⟶
      ((Stacks.PullbackModel.extendScalars Qobj.hom.right).obj
        (relativeDifferentials' Qobj.left.hom)).obj U :=
    (eP.hom.app U) ≫ (PresheafCotangent.augmentedModuleMap k).app U ≫ (eQ.inv.app U) with hΦextdef
  set Φlin : (C.obj U) ⊗[Pobj.left.right.obj U] Ω[(Pobj.left.right.obj U)⁄(A.obj U)] →ₗ[C.obj U]
      (C.obj U) ⊗[Qobj.left.right.obj U] Ω[(Qobj.left.right.obj U)⁄(A.obj U)] :=
    (TensorProduct.isBaseChange _ _ _).lift
      (((TensorProduct.mk _ _ _ 1).restrictScalars _).comp
        (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
          (Qobj.left.right.obj U))) with hΦlin
  let φ' : Ω[(Pobj.left.right.obj U)⁄(A.obj U)] →ₛₗ[(k.left.right.app U).hom]
      Ω[(Qobj.left.right.obj U)⁄(A.obj U)] :=
    { toFun := KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
        (Qobj.left.right.obj U)
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun r x => map_smul _ _ _ }
  set cand : ((Stacks.PullbackModel.extendScalars Pobj.hom.right).obj
        (relativeDifferentials' Pobj.left.hom)).obj U ⟶
      ((Stacks.PullbackModel.extendScalars Qobj.hom.right).obj
        (relativeDifferentials' Qobj.left.hom)).obj U :=
    Stacks.PullbackModel.baseChangeMap (Pobj.hom.right.app U).hom (Qobj.hom.right.app U).hom
        (fun r => (hwQT r).symm) φ'
      ≫ (ModuleCat.restrictScalarsId' (RingHom.id _) rfl).hom.app _ with hcand
  have hΦext : Φext = cand := by
    apply Stacks.PullbackModel.extendScalars_hom_ext (Pobj.hom.right.app U).hom
    intro ω
    have hP := extendScalarsIsoPullback_tmul_eq_unit Pobj U ω
    have hQ := extendScalarsIsoPullback_tmul_eq_unit Qobj U
      (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
        (Qobj.left.right.obj U) ω)
    show (eQ.inv.app U) ((PresheafCotangent.augmentedModuleMap k).app U
        ((eP.hom.app U) (Stacks.PullbackModel.tmul (Pobj.hom.right.app U).hom 1 ω))) =
      cand (Stacks.PullbackModel.tmul (Pobj.hom.right.app U).hom 1 ω)
    rw [show (eP.hom.app U) (Stacks.PullbackModel.tmul (Pobj.hom.right.app U).hom 1 ω) =
        UP ω from hP]
    rw [hunitQ ω]
    rw [show cand (Stacks.PullbackModel.tmul (Pobj.hom.right.app U).hom 1 ω) =
        Stacks.PullbackModel.tmul (Qobj.hom.right.app U).hom 1
          (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
            (Qobj.left.right.obj U) ω) from rfl]
    rw [← hUQ] at hQ
    rw [← hQ]
    exact congrArg (fun t => t.app U
      (Stacks.PullbackModel.tmul (Qobj.hom.right.app U).hom 1
        (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
          (Qobj.left.right.obj U) ω))) (Iso.hom_inv_id eQ)
  -- (d) candidate function = Φlin function
  have hfun : ∀ z : ((Stacks.PullbackModel.extendScalars Pobj.hom.right).obj
        (relativeDifferentials' Pobj.left.hom)).obj U, cand z = Φlin z := by
    intro z
    obtain ⟨z', rfl⟩ : ∃ w : (C.obj U) ⊗[Pobj.left.right.obj U]
        Ω[(Pobj.left.right.obj U)⁄(A.obj U)], w = z := ⟨z, rfl⟩
    induction z' using TensorProduct.inductionOn with
    | tmul b ω =>
      rw [show Φlin (b ⊗ₜ[Pobj.left.right.obj U] ω) =
          b ⊗ₜ[Qobj.left.right.obj U]
            (KaehlerDifferential.map (A.obj U) (A.obj U) (Pobj.left.right.obj U)
              (Qobj.left.right.obj U) ω)
        from towerTensorDifferentialsLift_tmul b ω]
      rfl
    | add x y hx hy =>
      have hc : cand (x + y) = cand x + cand y := map_add _ _ _
      have hΦ : Φlin (x + y) = Φlin x + Φlin y := map_add _ _ _
      rw [hc, hΦ, hx, hy]
      rfl
  have := hfs
  have hmonoΦ : Mono Φext := by
    rw [ModuleCat.mono_iff_injective, hΦext]
    have hinj : Function.Injective Φlin := towerTensorDifferentials_injective
    have hff := funext hfun
    rw [hff]
    exact hinj
  have hmonoAug : Mono ((PresheafCotangent.augmentedModuleMap k).app U) := by
    have mono_hom_app : ∀ {X' Y' : PresheafOfModulesOfCommRing.{u} C} (e : X' ≅ Y'),
        Mono (e.hom.app U) := by
      intro X' Y' e
      refine ⟨fun {Z} g₁ g₂ h => ?_⟩
      have h' := congrArg (· ≫ (e.inv.app U)) h
      simp only [CategoryTheory.Category.assoc, ← PresheafOfModules.comp_app, Iso.hom_inv_id,
        PresheafOfModules.id_app, CategoryTheory.Category.comp_id] at h'
      exact h'
    have mono_inv_app : ∀ {X' Y' : PresheafOfModulesOfCommRing.{u} C} (e : X' ≅ Y'),
        Mono (e.inv.app U) := by
      intro X' Y' e
      refine ⟨fun {Z} g₁ g₂ h => ?_⟩
      have h' := congrArg (· ≫ (e.hom.app U)) h
      simp only [CategoryTheory.Category.assoc, ← PresheafOfModules.comp_app, Iso.inv_hom_id,
        PresheafOfModules.id_app, CategoryTheory.Category.comp_id] at h'
      exact h'
    have key : (PresheafCotangent.augmentedModuleMap k).app U =
        (eP.inv.app U) ≫ Φext ≫ (eQ.hom.app U) := by
      rw [hΦextdef]
      simp only [← CategoryTheory.Category.assoc, ← PresheafOfModules.comp_app, Iso.inv_hom_id,
        CategoryTheory.Category.id_comp]
      rw [CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id]
    rw [key]
    have := hmonoΦ
    exact CategoryTheory.mono_comp' (mono_inv_app eP)
      (CategoryTheory.mono_comp' hmonoΦ (mono_hom_app eQ))
  exact hmonoAug

end TowerStage


section ShortExactOfMono
variable {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {A P R : Sheaf J CommRingCat.{u}}

/-- If the map of extended differentials of the tower resolution is a monomorphism,
then the tower row, which is that map followed by its cokernel projection, is short
exact. -/
theorem cotangentTowerRow_shortExact_of_mono (a : A ⟶ P) (b : P ⟶ R)
    [Mono ((towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom))] :
    (cotangentTowerRow a b).ShortExact := by
  rw [show cotangentTowerRow a b =
      ShortComplex.mk ((towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom))
        (Limits.cokernel.π _) (Limits.cokernel.condition _) from rfl]
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_cokernel ((towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom)))
    inferInstance inferInstance

end ShortExactOfMono

end HodgeAtoms.Stack

end
