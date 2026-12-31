module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.presheafOfModules_mkHom
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.presheafOfModules_mkHom.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import StacksFrontier.Homology.Tor.DerivedTensorUniverse

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary step for `etaleRestrict_tensorComparison`: on an affine étale object, the
component at that object of the tensor comparison constructed from `c` is bijective,
given that `c` is invertible at the representing affine scheme (the hypothesis `hc`).
The bilinear map `B` is the pointwise tensor pairing of compatible sections induced by
`c`, characterised at every scheme point `j` by `hB`. -/
private theorem etaleRestrict_affine_bijective {Y : StackInGroupoids.{u}}
    {M N P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid))}
    (c : M.val ⊗ N.val ⟶ P.val)
    (hc : ∀ x : Y.toSchPseudofunctor.CoGrothendieck, IsAffine x.base → IsIso (c.app (op x)))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hUaff : IsAffineEtaleObject U)
    (B : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U) →ₗ[globalFunctions U.V.obj]
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U) →ₗ[globalFunctions U.V.obj]
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor P U))
    (hB : ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U))
      (j : U.V.obj.Elements),
      (B s t).1 j = (c.app (op (etaleElemToCoGroth U j))).hom
        (TensorProduct.tmul _ (s.1 j) (t.1 j))) :
    Function.Bijective (TensorProduct.lift B) := by
  obtain ⟨A, hAaff, ⟨e⟩⟩ := hUaff
  -- The identification of `U.V.obj` with the representable presheaf of `A`.
  let p : U.V.obj ≅ yoneda.obj A :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e.hom_inv_id
      inv_hom_id := by
        change e.inv.hom ≫ e.hom.hom =
          𝟙 (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A).obj
        exact congrArg InducedCategory.Hom.hom e.inv_hom_id }
  -- `U.V.obj` is corepresented by `op A`.
  let hcorep : U.V.obj.CorepresentableBy (op A) :=
    { homEquiv := fun {Y} =>
        { toFun := fun f => p.inv.app Y f.unop
          invFun := fun x => (p.hom.app Y x).op
          left_inv := fun f => by
            have h := congrFun (congrArg (fun α => α.app Y) p.inv_hom_id) f.unop
            show (p.hom.app Y (p.inv.app Y f.unop)).op = f
            rw [show p.hom.app Y (p.inv.app Y f.unop) = f.unop from h]
            rfl
          right_inv := fun x => by
            have h := congrFun (congrArg (fun α => α.app Y) p.hom_inv_id) x
            show p.inv.app Y (p.hom.app Y x) = x
            exact h }
      homEquiv_comp := fun {Y Y'} g f => by
        have h := NatTrans.naturality_apply p.inv g f.unop
        exact h }
  -- The initial object of the category of elements of `U.V.obj`.
  let jA : U.V.obj.Elements :=
    U.V.obj.elementsMk (op A) (p.inv.app (op A) (𝟙 A))
  have hinit : Limits.IsInitial jA :=
    Functor.Elements.isInitialOfCorepresentableBy hcorep
  -- Evaluation at `jA` is bijective on compatible sections.
  have heval_bij : ∀ X : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)),
      Function.Bijective
        (fun s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor X U) => s.1 jA) := by
    intro X
    constructor
    · intro s t hst
      change s.1 jA = t.1 jA at hst
      apply Subtype.ext
      funext j
      have hj := s.2 (hinit.to j)
      have hj2 := t.2 (hinit.to j)
      rw [← hj, ← hj2, hst]
    · intro a
      refine ⟨⟨fun j => (etaleSectionsFunctor X U).map (hinit.to j) a, ?_⟩, ?_⟩
      · intro j j' g
        have hunique : hinit.to j ≫ g = hinit.to j' :=
          hinit.hom_ext _ _
        show ((etaleSectionsFunctor X U).map g).hom
            (((etaleSectionsFunctor X U).map (hinit.to j)).hom a) =
          ((etaleSectionsFunctor X U).map (hinit.to j')).hom a
        calc ((etaleSectionsFunctor X U).map g).hom
              (((etaleSectionsFunctor X U).map (hinit.to j)).hom a)
            = ((etaleSectionsFunctor X U).map (hinit.to j ≫ g)).hom a :=
            (ConcreteCategory.congr_hom
              ((etaleSectionsFunctor X U).map_comp (hinit.to j) g) a).symm
          _ = ((etaleSectionsFunctor X U).map (hinit.to j')).hom a := by
            rw [hunique]
      · have hid : hinit.to jA = 𝟙 jA :=
          hinit.hom_ext _ _
        show (etaleSectionsFunctor X U).map (hinit.to jA) a = a
        rw [hid]
        simp
  -- Evaluation at `jA` as a linear equivalence.
  have hevalEquiv : ∀ X : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)),
      ∃ e : ModuleCat.sectionsSubmodule (etaleSectionsFunctor X U) ≃ₗ[globalFunctions U.V.obj]
          (etaleSectionsFunctor X U).obj jA, ∀ s, e s = s.1 jA := by
    intro X
    exact ⟨LinearEquiv.ofBijective
      ((LinearMap.proj jA).comp (Submodule.subtype _)) (heval_bij X), fun s => rfl⟩
  choose evalEquiv hevalEquiv_apply using hevalEquiv
  -- Evaluation of global functions at `jA` is bijective.
  let σ : globalFunctions U.V.obj ≃+* Γ(A, ⊤) :=
    (RingEquiv.ofRingHom (globalFunctionsMap p.inv) (globalFunctionsMap p.hom)
      (by rw [globalFunctionsMap_comp, p.inv_hom_id, globalFunctionsMap_id])
      (by rw [globalFunctionsMap_comp, p.hom_inv_id, globalFunctionsMap_id])).trans
      (representedGlobalSectionsEvaluation A)
  have hσ : ∀ r, σ r = etaleGlobalEval U jA r := by
    intro r
    show representedGlobalSectionsEvaluation A (globalFunctionsMap p.inv r) = r.1 jA
    rw [representedGlobalSectionsEvaluation_apply, globalFunctionsMap_apply_val]
    rfl
  have hρ : Function.Bijective (etaleGlobalEval U jA) := by
    constructor
    · intro a b hab
      apply σ.bijective.1
      rw [hσ, hσ]
      exact hab
    · intro y
      obtain ⟨r, hr⟩ := σ.surjective y
      exact ⟨r, by rw [← hσ r]; exact hr⟩
  let ρeq : globalFunctions U.V.obj ≃+*
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
        (op (etaleElemToCoGroth U jA)) :=
    RingEquiv.ofBijective (etaleGlobalEval U jA) hρ
  have hcA : IsIso (c.app (op (etaleElemToCoGroth U jA))) :=
    hc _ (by rw [show (etaleElemToCoGroth U jA).base = A from rfl]; exact hAaff)
  -- Transport of scalar multiplication along `ρeq` on sections over `jA`.
  have hext_smul : ∀ (X : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
      (s : ↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
        Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U jA))))
      (m : X.val.obj (op (etaleElemToCoGroth U jA))),
      (evalEquiv X).symm (s • m) = (ρeq.symm s) • (evalEquiv X).symm m := by
    intro X s m
    apply (evalEquiv X).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
    show (s • m : X.val.obj (op (etaleElemToCoGroth U jA))) =
      (ρeq (ρeq.symm s)) • m
    rw [RingEquiv.apply_symm_apply]
  -- The inverse tensor map over the big ring, with scalars on the section tensor
  -- product transported along `ρeq`.
  letI : Module
      (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
        Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U jA))))
      (TensorProduct (globalFunctions U.V.obj) (ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U)) (ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U))) :=
    Module.compHom _ ρeq.symm.toRingHom
  have hBΨadd_left : ∀ (m₁ m₂ : M.val.obj (op (etaleElemToCoGroth U jA)))
      (n : N.val.obj (op (etaleElemToCoGroth U jA))),
      (evalEquiv M).symm (m₁ + m₂) ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n =
        ((evalEquiv M).symm m₁ ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n) +
          ((evalEquiv M).symm m₂ ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n) := by
    intro m₁ m₂ n
    rw [map_add, TensorProduct.add_tmul]
  have hBΨadd_right : ∀ (m : M.val.obj (op (etaleElemToCoGroth U jA)))
      (n₁ n₂ : N.val.obj (op (etaleElemToCoGroth U jA))),
      (evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm (n₁ + n₂) =
        ((evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n₁) +
          ((evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n₂) := by
    intro m n₁ n₂
    rw [map_add, TensorProduct.tmul_add]
  have hBΨsmul_left : ∀ (s : ↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
        Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U jA))))
      (m : M.val.obj (op (etaleElemToCoGroth U jA)))
      (n : N.val.obj (op (etaleElemToCoGroth U jA))),
      (evalEquiv M).symm (s • m) ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n =
        (ρeq.symm s) • ((evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj]
          (evalEquiv N).symm n) :=
    fun s m n => (congrArg (· ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n)
      (hext_smul M s m)).trans (TensorProduct.smul_tmul' _ _ _).symm
  have hBΨsmul_right : ∀ (s : ↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
        Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U jA))))
      (m : M.val.obj (op (etaleElemToCoGroth U jA)))
      (n : N.val.obj (op (etaleElemToCoGroth U jA))),
      (evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm (s • n) =
        (ρeq.symm s) • ((evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj]
          (evalEquiv N).symm n) :=
    fun s m n => (congrArg ((evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj] ·)
      (hext_smul N s n)).trans (TensorProduct.tmul_smul _ _ _)
  let BΨ := LinearMap.mk₂
    (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
      Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U jA))))
    (fun (m : M.val.obj (op (etaleElemToCoGroth U jA))) (n : N.val.obj (op (etaleElemToCoGroth U jA))) => (evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n)
    hBΨadd_left hBΨsmul_left hBΨadd_right hBΨsmul_right
  let Ψ := TensorProduct.lift BΨ
  let L : ModuleCat.sectionsSubmodule (etaleSectionsFunctor P U) →
      TensorProduct (globalFunctions U.V.obj)
        (ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
        (ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U)) :=
    fun p => Ψ ((inv (c.app (op (etaleElemToCoGroth U jA)))).hom (evalEquiv P p))
  have hinv : ∀ w, (inv (c.app (op (etaleElemToCoGroth U jA)))).hom
        ((c.app (op (etaleElemToCoGroth U jA))).hom w) = w := by
    intro w
    exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (c.app (op (etaleElemToCoGroth U jA)))) w
  have hhom : ∀ w, (c.app (op (etaleElemToCoGroth U jA))).hom
        ((inv (c.app (op (etaleElemToCoGroth U jA)))).hom w) = w := by
    intro w
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (c.app (op (etaleElemToCoGroth U jA)))) w
  -- Evaluation at `jA` of the lift applied to `Ψ`.
  have hLc : ∀ w, evalEquiv P (TensorProduct.lift B (Ψ w)) =
      (c.app (op (etaleElemToCoGroth U jA))).hom w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul m n =>
      show evalEquiv P (TensorProduct.lift B (Ψ (TensorProduct.tmul _ m n))) = _
      rw [TensorProduct.lift.tmul]
      show evalEquiv P (TensorProduct.lift B
        ((evalEquiv M).symm m ⊗ₜ[globalFunctions U.V.obj] (evalEquiv N).symm n)) = _
      rw [TensorProduct.lift.tmul, hevalEquiv_apply, hB, ← hevalEquiv_apply,
        ← hevalEquiv_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, hw₁, hw₂]
  have hLadd : ∀ a b : ModuleCat.sectionsSubmodule (etaleSectionsFunctor P U),
      L (a + b) = L a + L b := by
    intro a b
    show Ψ ((inv (c.app (op (etaleElemToCoGroth U jA)))).hom (evalEquiv P (a + b))) = _
    rw [map_add, map_add, map_add]
  have hLeft : ∀ q, L (TensorProduct.lift B q) = q := by
    intro q
    induction q using TensorProduct.inductionOn with
    | tmul s t =>
      show Ψ ((inv (c.app (op (etaleElemToCoGroth U jA)))).hom
        (evalEquiv P (TensorProduct.lift B (TensorProduct.tmul _ s t)))) =
        TensorProduct.tmul _ s t
      have hev : evalEquiv P (TensorProduct.lift B (TensorProduct.tmul _ s t)) =
          (c.app (op (etaleElemToCoGroth U jA))).hom
            (TensorProduct.tmul _ (evalEquiv M s) (evalEquiv N t)) := by
        rw [TensorProduct.lift.tmul, hevalEquiv_apply, hB, hevalEquiv_apply, hevalEquiv_apply]
      rw [hev, hinv, TensorProduct.lift.tmul]
      show (evalEquiv M).symm (evalEquiv M s) ⊗ₜ[globalFunctions U.V.obj]
          (evalEquiv N).symm (evalEquiv N t) = TensorProduct.tmul _ s t
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    | add x y hx hy =>
      rw [map_add, hLadd, hx, hy]
  have hRight : ∀ p, TensorProduct.lift B (L p) = p := by
    intro p
    apply (evalEquiv P).injective
    show evalEquiv P (TensorProduct.lift B
      (Ψ ((inv (c.app (op (etaleElemToCoGroth U jA)))).hom (evalEquiv P p)))) =
      evalEquiv P p
    rw [hLc, hhom]
  have hbij : Function.Bijective (TensorProduct.lift B) :=
    ⟨Function.LeftInverse.injective hLeft, Function.RightInverse.surjective hRight⟩
  exact hbij

set_option backward.isDefEq.respectTransparency false in
/-- Passing to compatible sections on the small étale site takes a sectionwise tensor
comparison on the big fppf site to one on the small site, preserving invertibility on
affine test objects. -/
@[blueprint "etale_restrict_tensor_comparison"]
theorem etaleRestrict_tensorComparison {Y : StackInGroupoids.{u}}
    {M N P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid))}
    (c : M.val ⊗ N.val ⟶ P.val)
    (hc : ∀ x : Y.toSchPseudofunctor.CoGrothendieck, IsAffine x.base → IsIso (c.app (op x))) :
    ∃ d : stackFiniteLocallyFree_etalePresheaf M ⊗ stackFiniteLocallyFree_etalePresheaf N ⟶
        stackFiniteLocallyFree_etalePresheaf P,
      ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor, IsAffineEtaleObject U →
        IsIso (d.app (op U)) := by
  -- The map of `etaleSectionsFunctor X U` along `g` is the restriction map of `X`.
  have hfunmap : ∀ (X : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
      (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      {j j' : U.V.obj.Elements} (g : j ⟶ j')
      (x : X.val.obj (op (etaleElemToCoGroth U j))),
      (etaleSectionsFunctor X U).map g x =
        X.val.map (etaleElemHomToCoGroth U g).op x := by
    intro X U j j' g x
    show (((ModuleCat.restrictScalars (etaleGlobalEval U j)).map
        (X.val.map (etaleElemHomToCoGroth U g).op)) ≫
      (ModuleCat.restrictScalarsComp' (etaleGlobalEval U j)
        (RingCat.Hom.hom ((TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.map
            (etaleElemHomToCoGroth U g).op))
        (etaleGlobalEval U j') (RingHom.ext fun r => (r.2 g).symm)).inv.app _) x = _
    simp only [ConcreteCategory.comp_apply]
    rfl
  -- Naturality of `c` on pure tensors, in `ModuleCat.hom` form.
  have hnatc : ∀ {x y : Y.toSchPseudofunctor.CoGrothendieck} (ψ : y ⟶ x)
      (a : M.val.obj (op x)) (b : N.val.obj (op x)),
      (P.val.map ψ.op).hom ((c.app (op x)).hom (TensorProduct.tmul _ a b)) =
        (c.app (op y)).hom (TensorProduct.tmul _
          ((M.val.map ψ.op).hom a) ((N.val.map ψ.op).hom b) :
          (M.val ⊗ N.val).obj (op y)) := by
    intro x y ψ a b
    have h1 := PresheafOfModules.naturality_apply c ψ.op (TensorProduct.tmul _ a b)
    change (c.app (op y)).hom
        (((M.val ⊗ N.val).map ψ.op).hom (TensorProduct.tmul _ a b)) =
      (P.val.map ψ.op).hom ((c.app (op x)).hom (TensorProduct.tmul _ a b)) at h1
    have h2 : ((M.val ⊗ N.val).map ψ.op).hom (TensorProduct.tmul _ a b) =
        (TensorProduct.tmul _ ((M.val.map ψ.op).hom a) ((N.val.map ψ.op).hom b) :
          (M.val ⊗ N.val).obj (op y)) :=
      PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul _ a b
    rw [h2] at h1
    exact h1.symm
  -- Restriction of compatible sections along a morphism of the small étale site, pointwise.
  have hrestrict : ∀ (X : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
      {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor X U))
      (j : W.V.obj.Elements),
      (etaleGlobalSectionsRestrict X f s).1 j =
        (X.val.map (etaleSiteHomToCoGroth f j).op).hom
          (s.1 ((NatTrans.mapElements f.φ.hom).obj j)) := by
    intro X W U f s j
    rfl
  -- The restriction map of the étale restriction presheaf, pointwise.
  have hpresmap : ∀ (X : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
      {U W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ} (f : U ⟶ W)
      (s : (stackFiniteLocallyFree_etalePresheaf X).obj U),
      (stackFiniteLocallyFree_etalePresheaf X).map f s =
        etaleGlobalSectionsRestrict X f.unop s := by
    intro X U W f s
    rfl
  -- The pointwise tensor family is a compatible family of sections of `P`.
  have fam_mem : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U)),
      (fun j => ((c.app (op (etaleElemToCoGroth U j))).hom
          (TensorProduct.tmul _ (s.1 j) (t.1 j)) :
          (etaleSectionsFunctor P U).obj j)) ∈
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor P U) := by
    intro U s t j j' g
    have hs : (M.val.map (etaleElemHomToCoGroth U g).op).hom (s.1 j) = s.1 j' := by
      rw [← hfunmap M U g (s.1 j)]
      exact s.2 g
    have ht : (N.val.map (etaleElemHomToCoGroth U g).op).hom (t.1 j) = t.1 j' := by
      rw [← hfunmap N U g (t.1 j)]
      exact t.2 g
    show (P.val.map (etaleElemHomToCoGroth U g).op).hom
        ((c.app (op (etaleElemToCoGroth U j))).hom
          (TensorProduct.tmul _ (s.1 j) (t.1 j))) =
      (c.app (op (etaleElemToCoGroth U j'))).hom
        (TensorProduct.tmul _ (s.1 j') (t.1 j'))
    rw [hnatc (etaleElemHomToCoGroth U g) (s.1 j) (t.1 j), hs, ht]
  -- The pointwise tensor pairing `(s, t) ↦ (c_j (s_j ⊗ t_j))_j` of compatible sections.
  let fam : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U) →
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U) →
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor P U) :=
    fun U s t => ⟨fun j => ((c.app (op (etaleElemToCoGroth U j))).hom
        (TensorProduct.tmul _ (s.1 j) (t.1 j)) :
        (etaleSectionsFunctor P U).obj j), fam_mem U s t⟩
  have fam_apply : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U))
      (j : U.V.obj.Elements),
      (fam U s t).1 j = (c.app (op (etaleElemToCoGroth U j))).hom
        (TensorProduct.tmul _ (s.1 j) (t.1 j)) :=
    fun U s t j => rfl
  have fam_add_left : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s₁ s₂ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U)),
      fam U (s₁ + s₂) t = fam U s₁ t + fam U s₂ t := by
    intro U s₁ s₂ t
    apply Subtype.ext
    funext j
    simp only [fam_apply, Submodule.coe_add, Pi.add_apply]
    show (c.app (op (etaleElemToCoGroth U j))).hom
        (TensorProduct.tmul _ (s₁.1 j + s₂.1 j) (t.1 j)) =
      (c.app (op (etaleElemToCoGroth U j))).hom
          (TensorProduct.tmul _ (s₁.1 j) (t.1 j)) +
        (c.app (op (etaleElemToCoGroth U j))).hom
          (TensorProduct.tmul _ (s₂.1 j) (t.1 j))
    have key : ∀ (a₁ a₂ : M.val.obj (op (etaleElemToCoGroth U j)))
        (b : N.val.obj (op (etaleElemToCoGroth U j))),
        (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.tmul _ (a₁ + a₂) b) =
          (c.app (op (etaleElemToCoGroth U j))).hom (TensorProduct.tmul _ a₁ b) +
            (c.app (op (etaleElemToCoGroth U j))).hom (TensorProduct.tmul _ a₂ b) :=
      fun a₁ a₂ b => (congrArg (c.app (op (etaleElemToCoGroth U j))).hom
        (TensorProduct.add_tmul a₁ a₂ b)).trans (map_add _ _ _)
    exact key (s₁.1 j) (s₂.1 j) (t.1 j)
  have fam_smul_left : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (r : globalFunctions U.V.obj)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U)),
      fam U (r • s) t = r • fam U s t := by
    intro U r s t
    apply Subtype.ext
    funext j
    simp only [fam_apply, Submodule.coe_smul, Pi.smul_apply]
    have key : ∀ (a : M.val.obj (op (etaleElemToCoGroth U j)))
        (b : N.val.obj (op (etaleElemToCoGroth U j))),
        (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.tmul _ ((etaleGlobalEval U j r) • a) b) =
          (etaleGlobalEval U j r) • (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.tmul _ a b) := by
      intro a b
      haveI : SMulCommClass
          (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
            Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U j))))
          (↑((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
              Y.isGroupoid)).obj.obj (op (etaleElemToCoGroth U j))))
          (M.val.obj (op (etaleElemToCoGroth U j))) :=
        smulCommClass_self _ _
      show (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.mk
              (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
                Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U j))))
              (M.val.obj (op (etaleElemToCoGroth U j)))
              (N.val.obj (op (etaleElemToCoGroth U j)))
              ((etaleGlobalEval U j r) • a) b) =
          (etaleGlobalEval U j r) • (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.mk
              (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
                Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U j))))
              (M.val.obj (op (etaleElemToCoGroth U j)))
              (N.val.obj (op (etaleElemToCoGroth U j))) a b)
      rw [map_smul, LinearMap.smul_apply, map_smul]
    exact key (s.1 j) (t.1 j)
  have fam_add_right : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t₁ t₂ : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U)),
      fam U s (t₁ + t₂) = fam U s t₁ + fam U s t₂ := by
    intro U s t₁ t₂
    apply Subtype.ext
    funext j
    simp only [fam_apply, Submodule.coe_add, Pi.add_apply]
    show (c.app (op (etaleElemToCoGroth U j))).hom
        (TensorProduct.tmul _ (s.1 j) (t₁.1 j + t₂.1 j)) =
      (c.app (op (etaleElemToCoGroth U j))).hom
          (TensorProduct.tmul _ (s.1 j) (t₁.1 j)) +
        (c.app (op (etaleElemToCoGroth U j))).hom
          (TensorProduct.tmul _ (s.1 j) (t₂.1 j))
    have key : ∀ (a : M.val.obj (op (etaleElemToCoGroth U j)))
        (b₁ b₂ : N.val.obj (op (etaleElemToCoGroth U j))),
        (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.tmul _ a (b₁ + b₂)) =
          (c.app (op (etaleElemToCoGroth U j))).hom (TensorProduct.tmul _ a b₁) +
            (c.app (op (etaleElemToCoGroth U j))).hom (TensorProduct.tmul _ a b₂) :=
      fun a b₁ b₂ => (congrArg (c.app (op (etaleElemToCoGroth U j))).hom
        (TensorProduct.tmul_add a b₁ b₂)).trans (map_add _ _ _)
    exact key (s.1 j) (t₁.1 j) (t₂.1 j)
  have fam_smul_right : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (r : globalFunctions U.V.obj)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U)),
      fam U s (r • t) = r • fam U s t := by
    intro U r s t
    apply Subtype.ext
    funext j
    simp only [fam_apply, Submodule.coe_smul, Pi.smul_apply]
    have key : ∀ (a : M.val.obj (op (etaleElemToCoGroth U j)))
        (b : N.val.obj (op (etaleElemToCoGroth U j))),
        (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.tmul _ a ((etaleGlobalEval U j r) • b)) =
          (etaleGlobalEval U j r) • (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.tmul _ a b) := by
      intro a b
      haveI : SMulCommClass
          (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
            Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U j))))
          (↑((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
              Y.isGroupoid)).obj.obj (op (etaleElemToCoGroth U j))))
          (M.val.obj (op (etaleElemToCoGroth U j))) :=
        smulCommClass_self _ _
      show (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.mk
              (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
                Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U j))))
              (M.val.obj (op (etaleElemToCoGroth U j)))
              (N.val.obj (op (etaleElemToCoGroth U j)))
              a ((etaleGlobalEval U j r) • b)) =
          (etaleGlobalEval U j r) • (c.app (op (etaleElemToCoGroth U j))).hom
            (TensorProduct.mk
              (↑((StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
                Y.isGroupoid).obj.obj (op (etaleElemToCoGroth U j))))
              (M.val.obj (op (etaleElemToCoGroth U j)))
              (N.val.obj (op (etaleElemToCoGroth U j))) a b)
      rw [map_smul]
      exact map_smul (c.app (op (etaleElemToCoGroth U j))).hom
        (etaleGlobalEval U j r) _
    exact key (s.1 j) (t.1 j)
  -- The pairing as a bilinear map of sections.
  let B : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U) →ₗ[globalFunctions U.V.obj]
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U) →ₗ[globalFunctions U.V.obj]
          ModuleCat.sectionsSubmodule (etaleSectionsFunctor P U) := fun U =>
    { toFun := fun s =>
        { toFun := fam U s
          map_add' := fun t₁ t₂ => fam_add_right U s t₁ t₂
          map_smul' := fun r t => fam_smul_right U r s t }
      map_add' := fun s₁ s₂ => by
        apply LinearMap.ext
        intro t
        exact fam_add_left U s₁ s₂ t
      map_smul' := fun r s => by
        apply LinearMap.ext
        intro t
        show fam U (r • s) t = r • fam U s t
        exact fam_smul_left U r s t }
  have B_tmul : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N U)),
      TensorProduct.lift (B U) (TensorProduct.tmul _ s t) = fam U s t :=
    fun U s t => TensorProduct.lift.tmul s t
  -- The induced morphism of étale restriction presheaves.
  refine ⟨presheafOfModules_mkHom _ _
    (fun U x => TensorProduct.lift (B U.unop) x)
    (fun U x y => map_add _ x y)
    (fun U r x => map_smul _ r x) ?_, ?_⟩
  · -- Naturality of the induced morphism.
    intro U W f x
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      apply Subtype.ext
      funext j
      have htmap := PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
        (M₁ := stackFiniteLocallyFree_etalePresheaf M)
        (M₂ := stackFiniteLocallyFree_etalePresheaf N) f s t
      have e : TensorProduct.lift (B W.unop)
            (((stackFiniteLocallyFree_etalePresheaf M ⊗
                stackFiniteLocallyFree_etalePresheaf N).map f)
              (TensorProduct.tmul _ s t)) =
          fam W.unop ((stackFiniteLocallyFree_etalePresheaf M).map f s)
            ((stackFiniteLocallyFree_etalePresheaf N).map f t) :=
        congrArg (TensorProduct.lift (B W.unop)) htmap
      rw [e]
      show (fam W.unop (etaleGlobalSectionsRestrict M f.unop s)
            (etaleGlobalSectionsRestrict N f.unop t)).1 j =
          (etaleGlobalSectionsRestrict P f.unop (fam U.unop s t)).1 j
      have hM : (etaleGlobalSectionsRestrict M f.unop s).1 j =
          (M.val.map (etaleSiteHomToCoGroth f.unop j).op).hom
            (s.1 ((NatTrans.mapElements f.unop.φ.hom).obj j)) :=
        hrestrict M f.unop s j
      have hN : (etaleGlobalSectionsRestrict N f.unop t).1 j =
          (N.val.map (etaleSiteHomToCoGroth f.unop j).op).hom
            (t.1 ((NatTrans.mapElements f.unop.φ.hom).obj j)) :=
        hrestrict N f.unop t j
      have hP : (etaleGlobalSectionsRestrict P f.unop (fam U.unop s t)).1 j =
          (P.val.map (etaleSiteHomToCoGroth f.unop j).op).hom
            ((fam U.unop s t).1 ((NatTrans.mapElements f.unop.φ.hom).obj j)) :=
        hrestrict P f.unop (fam U.unop s t) j
      have hfamP : (fam U.unop s t).1 ((NatTrans.mapElements f.unop.φ.hom).obj j) =
          (c.app (op (etaleElemToCoGroth U.unop
            ((NatTrans.mapElements f.unop.φ.hom).obj j)))).hom
            (TensorProduct.tmul _
              (s.1 ((NatTrans.mapElements f.unop.φ.hom).obj j))
              (t.1 ((NatTrans.mapElements f.unop.φ.hom).obj j))) :=
        fam_apply _ _ _ _
      rw [fam_apply, hM, hN, hP, hfamP]
      exact (hnatc (etaleSiteHomToCoGroth f.unop j) _ _).symm
    | add x y hx hy =>
      change TensorProduct.lift (B W.unop)
          (((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom (x + y)) =
        ((stackFiniteLocallyFree_etalePresheaf P).map f).hom
          (TensorProduct.lift (B U.unop) (x + y))
      have hx' : TensorProduct.lift (B W.unop)
          (((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom x) =
        ((stackFiniteLocallyFree_etalePresheaf P).map f).hom
          (TensorProduct.lift (B U.unop) x) := hx
      have hy' : TensorProduct.lift (B W.unop)
          (((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom y) =
        ((stackFiniteLocallyFree_etalePresheaf P).map f).hom
          (TensorProduct.lift (B U.unop) y) := hy
      have e1 : (((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom (x + y)) =
          (((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom x) +
            (((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom y) :=
        map_add _ _ _
      have e2 : TensorProduct.lift (B W.unop)
          ((((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom x) +
            (((stackFiniteLocallyFree_etalePresheaf M ⊗
              stackFiniteLocallyFree_etalePresheaf N).map f).hom y)) =
          TensorProduct.lift (B W.unop)
              (((stackFiniteLocallyFree_etalePresheaf M ⊗
                  stackFiniteLocallyFree_etalePresheaf N).map f).hom x) +
            TensorProduct.lift (B W.unop)
              (((stackFiniteLocallyFree_etalePresheaf M ⊗
                  stackFiniteLocallyFree_etalePresheaf N).map f).hom y) :=
        map_add _ _ _
      have e3 : ((stackFiniteLocallyFree_etalePresheaf P).map f).hom
          (TensorProduct.lift (B U.unop) x + TensorProduct.lift (B U.unop) y) =
          ((stackFiniteLocallyFree_etalePresheaf P).map f).hom
              (TensorProduct.lift (B U.unop) x) +
            ((stackFiniteLocallyFree_etalePresheaf P).map f).hom
              (TensorProduct.lift (B U.unop) y) :=
        map_add _ _ _
      have e4 : TensorProduct.lift (B U.unop) (x + y) =
          TensorProduct.lift (B U.unop) x + TensorProduct.lift (B U.unop) y :=
        map_add _ _ _
      rw [e1, e2, hx', hy', e4, e3]
  · -- Invertibility on affine étale objects.
    intro U hUaff
    have hbij : Function.Bijective (TensorProduct.lift (B U)) :=
      etaleRestrict_affine_bijective c hc U hUaff (B U) (fun s t j => fam_apply U s t j)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro a b hab
      rw [presheafOfModules_mkHom_app_apply, presheafOfModules_mkHom_app_apply] at hab
      exact hbij.1 hab
    · intro b
      obtain ⟨a, ha⟩ := hbij.2 b
      refine ⟨a, ?_⟩
      conv_lhs => rw [presheafOfModules_mkHom_app_apply]
      exact ha

end HodgeAtoms.Stack
