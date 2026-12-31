module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat.api
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_over_bridge

public noncomputable section


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- The module isomorphism induced by an isomorphism of finite locally free sheaves and
the free sheaf. -/
noncomputable def flfToFreeModIso {X : Scheme.{0}} {E : FiniteLocallyFreeSheaf X}
    {n : ℕ} (e : E ≅ FiniteLocallyFreeSheaf.free X (Fin n)) :
    E.obj ≅ SheafOfModules.free (R := X.ringCatSheaf) (Fin n) :=
  (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e ≪≫
    eqToIso (FiniteLocallyFreeSheaf.free_obj X (Fin n))

/-- The dual trivialization induced by a trivialization of a finite locally free sheaf. -/
noncomputable def dualFreeIsoOfIso {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X)
    (n : ℕ) (e : E ≅ FiniteLocallyFreeSheaf.free X (Fin n)) :
    FiniteLocallyFreeSheaf.dual E ≅ FiniteLocallyFreeSheaf.free X (Fin n) :=
  (FiniteLocallyFreeSheaf.dualIsoOfIso e).symm ≪≫
    (FiniteLocallyFreeSheaf.freeIsoDual X (Fin n)).symm

/-- A general dual trivialization of the pullback of a finite locally free sheaf. -/
noncomputable def dualTrivOfIso {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : FiniteLocallyFreeSheaf Y) (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback f).obj M ≅
      FiniteLocallyFreeSheaf.free X (Fin n)) :
    (FiniteLocallyFreeSheaf.pullback f).obj (FiniteLocallyFreeSheaf.dual M) ≅
      FiniteLocallyFreeSheaf.free X (Fin n) :=
  FiniteLocallyFreeSheaf.pullbackDualIso f M ≪≫
    dualFreeIsoOfIso ((FiniteLocallyFreeSheaf.pullback f).obj M) n e0

/-- The inverse of the dual trivialization of a pullback, followed by the comparison of the
pullback of the dual with the dual of the pullback, is the inverse of the dual trivialization
of the pulled-back sheaf. -/
theorem dualTrivOfIso_inv_comp {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : FiniteLocallyFreeSheaf Y) (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback f).obj M ≅
      FiniteLocallyFreeSheaf.free X (Fin n)) :
    (dualTrivOfIso f M n e0).inv ≫ (FiniteLocallyFreeSheaf.pullbackDualIso f M).hom =
      (dualFreeIsoOfIso ((FiniteLocallyFreeSheaf.pullback f).obj M) n e0).inv := by
  dsimp only [dualTrivOfIso]
  rw [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- For sheaves of modules on a scheme, the tensor of sections agrees with the tensor map
of the forgetful functor. -/
theorem tmulRight_eq_forget_mu {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
    (n : Γ(N, U)) (m : Γ(M, U)) :
    Scheme.Modules.tmulRight M n m =
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget X.ringCatSheaf) M N).app (op U))
        (m ⊗ₜ n) := by
  have h1 := TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom X.sheaf M N
  have h1' : Functor.LaxMonoidal.μ (SheafOfModules.forget X.ringCatSheaf) M N ≫
      (SheafOfModules.forget X.ringCatSheaf).map (M.tensorUnderlyingIso N).hom =
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (M.val ⊗ N.val) := by
    simpa only [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app] using h1
  -- use h1' below
  clear h1
  haveI : IsIso ((M.tensorUnderlyingIso N).hom.val.app (op U)) :=
    Functor.map_isIso (SheafOfModules.evaluation X.ringCatSheaf (op U))
      (M.tensorUnderlyingIso N).hom
  have hinj : Function.Injective ((M.tensorUnderlyingIso N).hom.val.app (op U)) :=
    (ConcreteCategory.bijective_of_isIso _).injective
  apply hinj
  have h2 := Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight (F := M) (L := N)
    (U := U) (e := n) (t := m)
  have h1app := congrArg (fun φ =>
    φ.app (op U) (m ⊗ₜ n)) h1'
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h1app
  erw [h2]
  rw [SheafOfModules.forget_map] at h1app
  exact h1app.symm

/-- The inverse of the module isomorphism of a trivialization is the underlying map of its
inverse. -/
theorem flfToFreeModIso_inv {X : Scheme.{0}} {E : FiniteLocallyFreeSheaf X} {n : ℕ}
    (e : E ≅ FiniteLocallyFreeSheaf.free X (Fin n)) :
    (flfToFreeModIso e).inv = e.inv.hom :=
  Category.id_comp (obj := X.Modules) e.inv.hom

/-- The module isomorphism of a trivialization is the underlying map of the trivialization. -/
theorem flfToFreeModIso_hom {X : Scheme.{0}} {E : FiniteLocallyFreeSheaf X} {n : ℕ}
    (e : E ≅ FiniteLocallyFreeSheaf.free X (Fin n)) :
    (flfToFreeModIso e).hom = e.hom.hom :=
  Category.comp_id (obj := X.Modules) e.hom.hom

/-- The isomorphism of a free sheaf with its dual is, on modules, the dual basis
isomorphism. -/
theorem freeIsoDual_hom_hom_eq (X : Scheme.{0}) (n : ℕ) :
    (FiniteLocallyFreeSheaf.freeIsoDual X (Fin n)).hom.hom =
      (TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf) (Fin n)).inv :=
  (FiniteLocallyFreeSheaf.freeIsoDual_hom_hom (X := X) (Fin n)).trans
    ((Category.id_comp (obj := X.Modules) _).trans (Category.comp_id (obj := X.Modules) _))

/-- The inverse of the dual trivialization is the dual basis isomorphism of the free sheaf,
followed by precomposition with the trivialization. -/
theorem dualFreeIsoOfIso_inv_hom {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X)
    (n : ℕ) (e : E ≅ FiniteLocallyFreeSheaf.free X (Fin n)) :
    (dualFreeIsoOfIso E n e).inv.hom =
      (FiniteLocallyFreeSheaf.freeIsoDual X (Fin n)).hom.hom ≫
        (MonoidalClosed.pre e.hom.hom).app (𝟙_ X.Modules) := by
  have h0 : (dualFreeIsoOfIso E n e).inv = (FiniteLocallyFreeSheaf.freeIsoDual X (Fin n)).hom ≫
      (FiniteLocallyFreeSheaf.dualIsoOfIso e).hom := rfl
  have h1 : (FiniteLocallyFreeSheaf.dualIsoOfIso e).hom.hom =
      (MonoidalClosed.pre e.hom.hom).app (𝟙_ X.Modules) :=
    (congrArg (fun ψ => ψ.hom) (FiniteLocallyFreeSheaf.dualIsoOfIso_hom e)).trans
      (FiniteLocallyFreeSheaf.dualFunctor_map_hom e.hom.op)
  exact (congrArg (fun ψ => ψ.hom) h0).trans
    (congrArg (fun ψ => (FiniteLocallyFreeSheaf.freeIsoDual X (Fin n)).hom.hom ≫ ψ) h1)

section General

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For a sheaf of modules with an isomorphism to a free sheaf, evaluating the `l`-th basis
section against the `k`-th section of the dual basis is evaluating the corresponding sections of
the free sheaf. -/
theorem basis_tensor_dualBasis_ev (R : Sheaf J CommRingCat.{u}) {I : Type u} [Finite I]
    (E : SheafOfModules.{u} (ringCatSheaf R))
    (e : E ≅ SheafOfModules.free (R := ringCatSheaf R) I) (k l : I) :
    ((SheafOfModules.ιFree (R := ringCatSheaf R) l ≫ e.inv) ⊗ₘ
        (TauCeti.SheafOfModules.dualFreeι (R := R) k ≫
          (MonoidalClosed.pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) ≫
      (ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) =
    (SheafOfModules.ιFree (R := ringCatSheaf R) l ⊗ₘ
        TauCeti.SheafOfModules.dualFreeι (R := R) k) ≫
      (ihom.ev (SheafOfModules.free (R := ringCatSheaf R) I)).app
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) := by
  have hpre : (e.inv ⊗ₘ (MonoidalClosed.pre e.hom).app
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
        (ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) =
      (ihom.ev (SheafOfModules.free (R := ringCatSheaf R) I)).app
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc,
      MonoidalClosed.id_tensor_pre_app_comp_ev, ← Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  rw [← hpre, ← Category.assoc]
  exact (congrArg (fun ψ => ψ ≫ (ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)

end General

/-- The value of the evaluation pairing of a finite locally free sheaf on two global sections
given by maps from the unit is determined by the pairing of the two maps. -/
theorem flfEval_app_tmulRight_of_comp {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X)
    (a : 𝟙_ X.Modules ⟶ E.obj) (b : 𝟙_ X.Modules ⟶ (FiniteLocallyFreeSheaf.dual E).obj)
    (g : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)
    (hg : (a ⊗ₘ b) ≫ flfEval E = (ρ_ (𝟙_ X.Modules)).hom ≫ g) :
    Scheme.Modules.Hom.app (flfEval E) ⊤
      (Scheme.Modules.tmulRight (L := (FiniteLocallyFreeSheaf.dual E).obj) E.obj
        (b.val.app (op ⊤) (1 : (ringCatSheaf X.sheaf).obj.obj (op (⊤ : X.Opens))))
        (a.val.app (op ⊤) (1 : (ringCatSheaf X.sheaf).obj.obj (op (⊤ : X.Opens))))) =
      g.val.app (op ⊤) (1 : (ringCatSheaf X.sheaf).obj.obj (op (⊤ : X.Opens))) := by
  have htmul := (tmulRight_eq_forget_mu E.obj (FiniteLocallyFreeSheaf.dual E).obj ⊤
      (b.val.app (op ⊤) (1 : (ringCatSheaf X.sheaf).obj.obj (op (⊤ : X.Opens))))
      (a.val.app (op ⊤) (1 : (ringCatSheaf X.sheaf).obj.obj (op (⊤ : X.Opens))))).trans
    (HodgeAtoms.Stack.unitTensorHom_val_app (R := X.sheaf) (A := E.obj)
      (B := (FiniteLocallyFreeSheaf.dual E).obj) a b (op (⊤ : X.Opens))).symm
  refine (congrArg (Scheme.Modules.Hom.app (flfEval E) ⊤) htmul).trans ?_
  have hm : ((ρ_ (𝟙_ X.Modules)).inv ≫ (a ⊗ₘ b)) ≫ flfEval E = g := by
    rw [Category.assoc, hg, Iso.inv_hom_id_assoc]
  exact congrArg (fun ψ : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules =>
    ψ.val.app (op ⊤) (1 : (ringCatSheaf X.sheaf).obj.obj (op (⊤ : X.Opens)))) hm

/-- For a finite locally free sheaf `E` with a trivialization `e` and its induced dual
trivialization, the evaluation pairing on the corresponding basis sections is the
Kronecker delta. -/
theorem flfEval_free_basis_delta {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X)
    (n : ℕ) (e : E ≅ FiniteLocallyFreeSheaf.free X (Fin n)) (k l : Fin n) :
    Scheme.Modules.Hom.app (HodgeAtoms.Stack.flfEval E) ⊤
      (Scheme.Modules.tmulRight (L := (FiniteLocallyFreeSheaf.dual E).obj) E.obj
        ((flfToFreeModIso (dualFreeIsoOfIso E n e)).inv.val.app (op ⊤)
          ((SheafOfModules.freeSection (R := X.ringCatSheaf) k).eval (op ⊤)))
        ((flfToFreeModIso e).inv.val.app (op ⊤)
          ((SheafOfModules.freeSection (R := X.ringCatSheaf) l).eval (op ⊤))))
      = if k = l then (1 : Γ(X, ⊤)) else 0 := by
  let a : 𝟙_ X.Modules ⟶ E.obj :=
    SheafOfModules.ιFree (R := X.ringCatSheaf) l ≫ (flfToFreeModIso e).inv
  let b : 𝟙_ X.Modules ⟶ (FiniteLocallyFreeSheaf.dual E).obj :=
    SheafOfModules.ιFree (R := X.ringCatSheaf) k ≫
      (flfToFreeModIso (dualFreeIsoOfIso E n e)).inv
  let K : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) (Fin n)
  let f : E.obj ⟶ K := (flfToFreeModIso e).hom
  have hD : (flfToFreeModIso (dualFreeIsoOfIso E n e)).inv =
      (TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf) (Fin n)).inv ≫
        (MonoidalClosed.pre f).app (𝟙_ X.Modules) := by
    dsimp only [f]
    rw [flfToFreeModIso_inv, dualFreeIsoOfIso_inv_hom, flfToFreeModIso_hom,
      freeIsoDual_hom_hom_eq]
    rfl
  have hev : HodgeAtoms.Stack.flfEval E = (ihom.ev E.obj).app (𝟙_ X.Modules) := by
    rw [HodgeAtoms.Stack.flfEval_eq]
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hb : b = TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) k ≫
      (MonoidalClosed.pre f).app (𝟙_ X.Modules) :=
    (congrArg (fun ψ => SheafOfModules.ιFree (R := X.ringCatSheaf) k ≫ ψ) hD).trans
      ((Category.assoc (obj := X.Modules) _ _ _).symm.trans
        (congrArg (fun ψ => ψ ≫ (MonoidalClosed.pre f).app (𝟙_ X.Modules))
          ((Iso.comp_inv_eq (TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf) (Fin n))).mpr
            (TauCeti.SheafOfModules.dualFreeι_comp_dualFreeIso_hom (R := X.sheaf) k).symm)))
  have hab : (a ⊗ₘ b) ≫ flfEval E =
      (SheafOfModules.ιFree (R := X.ringCatSheaf) l ⊗ₘ
        TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) k) ≫
        (ihom.ev (SheafOfModules.free (R := ringCatSheaf X.sheaf) (Fin n))).app
          (𝟙_ (SheafOfModules.{0} (ringCatSheaf X.sheaf))) := by
    rw [hev, hb]
    exact basis_tensor_dualBasis_ev X.sheaf E.obj (flfToFreeModIso e) k l
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    exact flfEval_app_tmulRight_of_comp E a b (𝟙 _) (hab.trans
      ((TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev (R := X.sheaf) k).trans
        (Category.comp_id _).symm))
  · rw [if_neg hkl]
    exact flfEval_app_tmulRight_of_comp E a b 0 (hab.trans
      ((TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev_of_ne
        (R := X.sheaf) (fun h => hkl h.symm)).trans comp_zero.symm))

end HodgeAtoms.Stack
