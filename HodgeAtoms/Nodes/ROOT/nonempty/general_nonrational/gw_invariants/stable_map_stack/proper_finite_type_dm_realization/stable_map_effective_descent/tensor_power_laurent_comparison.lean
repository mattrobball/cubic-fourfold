module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.tensor_power_section_algebra
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.DirectImageAlgebra
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.AffineVeronese
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory TopologicalSpace
open Stacks.AmpleProjectiveImmersion (tensorPowerModule)
open scoped TensorProduct

namespace HodgeAtoms.HilbertGraph

variable {X : Scheme.{0}}

/-- Two additive families on the sections of a tensor product that commute with restriction and
agree on pure tensors agree. -/
theorem tensorSections_ext (F L H : X.Modules) (U : X.Opens)
    (φ ψ : ∀ V : X.Opens, V ≤ U → (Γ(F ⊗ L, V) →+ Γ(H, V)))
    (hφ : ∀ (V W : X.Opens) (hV : V ≤ U) (hWV : W ≤ V) (z : Γ(F ⊗ L, V)),
      H.presheaf.map (homOfLE hWV).op (φ V hV z) =
        φ W (hWV.trans hV) ((F ⊗ L).presheaf.map (homOfLE hWV).op z))
    (hψ : ∀ (V W : X.Opens) (hV : V ≤ U) (hWV : W ≤ V) (z : Γ(F ⊗ L, V)),
      H.presheaf.map (homOfLE hWV).op (ψ V hV z) =
        ψ W (hWV.trans hV) ((F ⊗ L).presheaf.map (homOfLE hWV).op z))
    (h : ∀ (V : X.Opens) (hV : V ≤ U) (e : Γ(L, V)) (t : Γ(F, V)),
      φ V hV (Scheme.Modules.tmulRight F e t) = ψ V hV (Scheme.Modules.tmulRight F e t))
    (z : Γ(F ⊗ L, U)) : φ U le_rfl z = ψ U le_rfl z := by
  let P := F.val ⊗ L.val
  let z' := Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).hom U z
  have key : ∀ x ∈ U, ∃ (V : X.Opens) (hVU : V ≤ U), x ∈ V ∧
      φ V hVU ((F ⊗ L).presheaf.map (homOfLE hVU).op z) =
        ψ V hVU ((F ⊗ L).presheaf.map (homOfLE hVU).op z) := by
    intro x hx
    have hs : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) := inferInstance
    obtain ⟨V, f, ⟨w, hw⟩, hxV⟩ := hs.imageSieve_mem (U := U) z' x hx
    refine ⟨V, f.le, hxV, ?_⟩
    have hcancel : ∀ z : Γ(F ⊗ L, V), Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv V
        (Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).hom V z) = z := fun z =>
      congrArg (fun φ => Scheme.Modules.Hom.app (X := X) φ V z)
        (F.tensorUnderlyingIso L).hom_inv_id
    let g := fun w => Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv V
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app
        (op V) w)
    have hz : (F ⊗ L).presheaf.map (homOfLE f.le).op z = g w := by
      have h1 : Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).hom V
          ((F ⊗ L).presheaf.map (homOfLE f.le).op z) =
          ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app
            (op V) w :=
        (NatTrans.naturality_apply
          (Scheme.Modules.Hom.mapPresheaf (X := X) (F.tensorUnderlyingIso L).hom)
          (homOfLE f.le).op z).trans hw.symm
      exact (hcancel _).symm.trans
        (congrArg (Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv V) h1)
    rw [hz]
    refine TensorProduct.inductionOn
      (motive := fun w => φ V f.le (g w) = ψ V f.le (g w)) w ?_ ?_
    · intro t e
      have h3 : g (t ⊗ₜ e) = Scheme.Modules.tmulRight F e t :=
        (congrArg (Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv V)
          (Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight F e t)).symm.trans (hcancel _)
      change φ V f.le (g (t ⊗ₜ e)) = ψ V f.le (g (t ⊗ₜ e))
      rw [h3]
      exact h V f.le e t
    · intro a b ha hb
      have h5 : g (a + b) = g a + g b := by
        refine (congrArg (Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv V)
          (map_add (((PresheafOfModules.sheafificationAdjunction
            (𝟙 X.ringCatSheaf.obj)).unit.app P).app (op V)).hom a b)).trans ?_
        exact (Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv V).hom.map_add _ _
      change φ V f.le (g (a + b)) = ψ V f.le (g (a + b))
      rw [h5, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb
  choose V hVU hxV hV using key
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨H.presheaf, H.isSheaf⟩
    (fun x : U => V x.1 x.2) U (fun x => homOfLE (hVU x.1 x.2))
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV x hx⟩) _ _ (fun x => ?_)
  exact (hφ U _ le_rfl (hVU x.1 x.2) z).trans
    ((hV x.1 x.2).trans (hψ U _ le_rfl (hVU x.1 x.2) z).symm)

/-- Right whiskering acts on a pure tensor through its first factor. -/
theorem whiskerRight_app_tmulRight {F F' L : X.Modules} (g : F ⟶ F') {U : X.Opens}
    (e : Γ(L, U)) (t : Γ(F, U)) :
    Scheme.Modules.Hom.app (g ▷ L) U (Scheme.Modules.tmulRight F e t) =
      Scheme.Modules.tmulRight F' e (Scheme.Modules.Hom.app g U t) := by
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) g L)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  exact h.symm

/-- The multiplication of the integer tensor powers of an invertible sheaf, as an isomorphism
out of the monoidal tensor product. -/
noncomputable def tensorPowerModuleMulIso (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (a b : ℤ) :
    tensorPowerModule X L a ⊗ tensorPowerModule X L b ≅ tensorPowerModule X L (a + b) := by
  haveI hL : Stacks.SheafOfModules.IsInvertible X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mpr inferInstance
  exact (tensorPowerModule X L a).tensorUnderlyingIso (tensorPowerModule X L b) ≪≫
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).leftAdjointUniq
      (Stacks.SheafOfModules.Invertible.structureSheafificationAdjunction X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X))).app
      ((tensorPowerModule X L a).val ⊗ (tensorPowerModule X L b).val) ≪≫
    Stacks.SheafOfModules.TensorPower.coherentMulIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L a b

/-- On a pure tensor, the multiplication isomorphism is the local product. -/
theorem tensorPowerModuleMulIso_app_tmulRight (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (a b : ℤ) (U : X.Opens)
    (x : Γ(tensorPowerModule X L a, U)) (y : Γ(tensorPowerModule X L b, U)) :
    Scheme.Modules.Hom.app (tensorPowerModuleMulIso L a b).hom U
        (Scheme.Modules.tmulRight (tensorPowerModule X L a) y x) =
      Stacks.TensorPowerDivision.localMul L (n := a) (m := b) x y := by
  haveI hL : Stacks.SheafOfModules.IsInvertible X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mpr inferInstance
  have h1 := Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight
    (tensorPowerModule X L a) y x
  have h2 := (TauCeti.SheafOfModules.sheafificationForgetAdjunction
    X.sheaf).unit_leftAdjointUniq_hom_app
    (Stacks.SheafOfModules.Invertible.structureSheafificationAdjunction X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X))
    ((tensorPowerModule X L a).val ⊗ (tensorPowerModule X L b).val)
  have h3 := Stacks.SheafOfModules.TensorPower.mulBilinear_app X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L a b (op U) x y
  refine Eq.trans ?_ h3.symm
  refine congrArg
    ((Stacks.SheafOfModules.TensorPower.coherentMulIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L a b).hom.val.app (op U)) ?_
  have h4 := (congrArg (fun p => (p.app (op U)).hom (x ⊗ₜ y))
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app X.sheaf
      ((tensorPowerModule X L a).val ⊗ (tensorPowerModule X L b).val))).trans h1.symm
  exact (congrArg
    ((((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).leftAdjointUniq
      (Stacks.SheafOfModules.Invertible.structureSheafificationAdjunction X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X))).hom.app
      ((tensorPowerModule X L a).val ⊗ (tensorPowerModule X L b).val)).val.app (op U))
      h4).symm.trans (congrArg (fun p => (p.app (op U)).hom (x ⊗ₜ y)) h2)

/-- The first integer tensor power of an invertible sheaf is the sheaf itself. -/
noncomputable def tensorPowerModuleOneIso (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] : tensorPowerModule X L 1 ≅ L := by
  haveI hL : Stacks.SheafOfModules.IsInvertible X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mpr inferInstance
  letI := Stacks.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible
    X.presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L
  exact Stacks.SheafOfModules.TensorPower.tensorPowerOneIso X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L

/-- The comparison of TauCeti's tensor powers of an invertible sheaf with the integer tensor
powers in nonnegative degrees. -/
noncomputable def tensorPowLaurentIso (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] :
    (n : ℕ) → (TauCeti.tensorPow L n ≅ tensorPowerModule X L (n : ℤ))
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso L (tensorPowLaurentIso L n) ≪≫
      whiskerRightIso (tensorPowerModuleOneIso L).symm
        (tensorPowerModule X L (n : ℤ)) ≪≫
      tensorPowerModuleMulIso L 1 (n : ℤ) ≪≫
      eqToIso (congrArg (fun k : ℕ => tensorPowerModule X L (k : ℤ)) (Nat.add_comm 1 n))

/-- The comparison of tensor powers carries `tensorMul` to the local product. -/
theorem tensorPowLaurentIso_tensorMul (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (n m : ℕ) (U : X.Opens) (x : Γ(TauCeti.tensorPow L n, U))
    (y : Γ(TauCeti.tensorPow L m, U)) :
    Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + m)).hom U
        (Scheme.Modules.Hom.app (tensorMul L n m) U
          (Scheme.Modules.tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) y x)) =
      Stacks.TensorPowerDivision.localMul L (n := (n : ℤ)) (m := (m : ℤ))
        (Scheme.Modules.Hom.app (tensorPowLaurentIso L n).hom U x)
        (Scheme.Modules.Hom.app (tensorPowLaurentIso L m).hom U y) := by
  let R := Stacks.RelativeAmple.directImageAlgebra (𝟙 X) L
  have hmul : ∀ (V : X.Opens) (i j : ℕ) (a : Γ(tensorPowerModule X L (i : ℤ), V))
      (b : Γ(tensorPowerModule X L (j : ℤ), V)),
      DirectSum.of (R.sectionPieces V) (i + j)
          (Stacks.TensorPowerDivision.localMul L (n := (i : ℤ)) (m := (j : ℤ)) a b) =
        DirectSum.of (R.sectionPieces V) i a * DirectSum.of (R.sectionPieces V) j b :=
    fun V i j a b => (DirectSum.of_mul_of (A := R.sectionPieces V) a b).symm
  have hcast : ∀ (V : X.Opens) (i j : ℕ) (h : i = j) (z : Γ(TauCeti.tensorPow L i, V)),
      DirectSum.of (R.sectionPieces V) j
          (Scheme.Modules.Hom.app (tensorPowLaurentIso L j).hom V
            (Scheme.Modules.Hom.app (eqToHom (congrArg (TauCeti.tensorPow L) h)) V z)) =
        DirectSum.of (R.sectionPieces V) i
          (Scheme.Modules.Hom.app (tensorPowLaurentIso L i).hom V z) := by
    intro V i j h z
    subst h
    rfl
  induction n generalizing U with
  | zero =>
    change Γ(X, U) at x
    apply DirectSum.of_injective (β := R.sectionPieces U) (0 + m)
    refine Eq.trans ?_ (hmul U 0 m _ _).symm
    have h1 : Scheme.Modules.Hom.app (tensorMul L 0 m) U
          (Scheme.Modules.tmulRight (TauCeti.tensorPow L 0) (L := TauCeti.tensorPow L m) y x) =
        Scheme.Modules.Hom.app
          (eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm m 0))) U (x • y) := by
      rw [tensorMul_def, TauCeti.tensorPowAddIso_zero]
      exact congrArg (Scheme.Modules.Hom.app
        (eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm m 0))) U)
        (Scheme.Modules.leftUnitor_hom_app_tmulRight x y)
    rw [h1]
    refine (hcast U m (0 + m) (Nat.add_comm m 0) _).trans ?_
    have h2 : Scheme.Modules.Hom.app (tensorPowLaurentIso L 0).hom U x = x • R.one U :=
      (mul_one (M := Γ(X, U)) x).symm
    rw [h2, Scheme.Modules.Hom.app_smul]
    exact (R.strHom_mul_of U x _).symm
  | succ n ih =>
    have hsucc : ∀ (k : ℕ) (V : X.Opens) (x' : Γ(TauCeti.tensorPow L k, V)) (a : Γ(L, V)),
        DirectSum.of (R.sectionPieces V) (k + 1)
            (Scheme.Modules.Hom.app (tensorPowLaurentIso L (k + 1)).hom V
              (Scheme.Modules.tmulRight L x' a)) =
          DirectSum.of (R.sectionPieces V) 1
              (Scheme.Modules.Hom.app (tensorPowerModuleOneIso L).inv V a) *
            DirectSum.of (R.sectionPieces V) k
              (Scheme.Modules.Hom.app (tensorPowLaurentIso L k).hom V x') := by
      intro k V x' a
      have h1 : Scheme.Modules.Hom.app (tensorPowLaurentIso L (k + 1)).hom V
            (Scheme.Modules.tmulRight L x' a) =
          Scheme.Modules.Hom.app (eqToHom (congrArg
              (fun k : ℕ => tensorPowerModule X L (k : ℤ)) (Nat.add_comm 1 k))) V
            (Stacks.TensorPowerDivision.localMul L (n := ((1 : ℕ) : ℤ)) (m := (k : ℤ))
              (Scheme.Modules.Hom.app (tensorPowerModuleOneIso L).inv V a)
              (Scheme.Modules.Hom.app (tensorPowLaurentIso L k).hom V x')) := by
        refine congrArg (Scheme.Modules.Hom.app (eqToHom (congrArg
          (fun k : ℕ => tensorPowerModule X L (k : ℤ)) (Nat.add_comm 1 k))) V) ?_
        refine Eq.trans (congrArg (Scheme.Modules.Hom.app (tensorPowerModuleMulIso L 1 (k : ℤ)).hom V)
          ?_) (tensorPowerModuleMulIso_app_tmulRight L 1 (k : ℤ) V _ _)
        refine Eq.trans (congrArg (Scheme.Modules.Hom.app
          ((tensorPowerModuleOneIso L).inv ▷ tensorPowerModule X L (k : ℤ)) V)
          (Scheme.Modules.whiskerLeft_app_tmulRight L (tensorPowLaurentIso L k).hom x' a)) ?_
        exact whiskerRight_app_tmulRight (tensorPowerModuleOneIso L).inv _ a
      rw [h1]
      have h2 : ∀ (i j : ℕ) (h : i = j) (w : Γ(tensorPowerModule X L (i : ℤ), V)),
          DirectSum.of (R.sectionPieces V) j
              (Scheme.Modules.Hom.app (eqToHom (congrArg
                (fun k : ℕ => tensorPowerModule X L (k : ℤ)) h)) V w) =
            DirectSum.of (R.sectionPieces V) i w := by
        intro i j h w
        subst h
        rfl
      exact (h2 (1 + k) (k + 1) (Nat.add_comm 1 k) _).trans (hmul V 1 k _ _)
    let yr : ∀ V : X.Opens, V ≤ U → Γ(TauCeti.tensorPow L m, V) := fun V hV =>
      (TauCeti.tensorPow L m).presheaf.map (homOfLE hV).op y
    have hyr : ∀ (V W : X.Opens) (hV : V ≤ U) (hWV : W ≤ V),
        (TauCeti.tensorPow L m).presheaf.map (homOfLE hWV).op (yr V hV) =
          yr W (hWV.trans hV) := by
      intro V W hV hWV
      exact (ConcreteCategory.congr_hom ((TauCeti.tensorPow L m).presheaf.map_comp
        (homOfLE hV).op (homOfLE hWV).op) y).symm
    let φ : ∀ V : X.Opens, V ≤ U → (Γ(L ⊗ TauCeti.tensorPow L n, V) →+
        Γ(tensorPowerModule X L ((n + 1 + m : ℕ) : ℤ), V)) := fun V hV =>
      (Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + 1 + m)).hom V).hom.comp
        ((Scheme.Modules.Hom.app (tensorMul L (n + 1) m) V).hom.comp
          (Scheme.Modules.tmulRight (TauCeti.tensorPow L (n + 1)) (L := TauCeti.tensorPow L m) (yr V hV)).toAddMonoidHom)
    let ψ : ∀ V : X.Opens, V ≤ U → (Γ(L ⊗ TauCeti.tensorPow L n, V) →+
        Γ(tensorPowerModule X L ((n + 1 + m : ℕ) : ℤ), V)) := fun V hV =>
      (((Stacks.TensorPowerDivision.localMulBilinear L ((n + 1 : ℕ) : ℤ) (m : ℤ)).app
          (op V)).flip
        (Scheme.Modules.Hom.app (tensorPowLaurentIso L m).hom V (yr V hV))).comp
        (Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + 1)).hom V).hom
    have key := tensorSections_ext L (TauCeti.tensorPow L n)
      (tensorPowerModule X L ((n + 1 + m : ℕ) : ℤ)) U φ ψ
      (by
        intro V W hV hWV z
        refine (NatTrans.naturality_apply (Scheme.Modules.Hom.mapPresheaf
          (tensorPowLaurentIso L (n + 1 + m)).hom) (homOfLE hWV).op _).symm.trans ?_
        refine congrArg (Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + 1 + m)).hom W) ?_
        refine (NatTrans.naturality_apply (Scheme.Modules.Hom.mapPresheaf
          (tensorMul L (n + 1) m)) (homOfLE hWV).op _).symm.trans ?_
        refine congrArg (Scheme.Modules.Hom.app (tensorMul L (n + 1) m) W) ?_
        refine (Scheme.Modules.map_tmulRight (TauCeti.tensorPow L (n + 1)) (homOfLE hWV)
          (yr V hV) z).trans ?_
        rw [hyr V W hV hWV]
        rfl)
      (by
        intro V W hV hWV z
        refine ((Stacks.TensorPowerDivision.localMulBilinear L ((n + 1 : ℕ) : ℤ) (m : ℤ)).naturality
          (homOfLE hWV).op _ _).trans ?_
        refine congrArg₂ (fun a b => (Stacks.TensorPowerDivision.localMulBilinear L
          ((n + 1 : ℕ) : ℤ) (m : ℤ)).app (op W) a b) ?_ ?_
        · exact (NatTrans.naturality_apply (Scheme.Modules.Hom.mapPresheaf
            (tensorPowLaurentIso L (n + 1)).hom) (homOfLE hWV).op z).symm
        · exact (NatTrans.naturality_apply (Scheme.Modules.Hom.mapPresheaf
            (tensorPowLaurentIso L m).hom) (homOfLE hWV).op _).symm.trans
            (congrArg (Scheme.Modules.Hom.app (tensorPowLaurentIso L m).hom W)
              (hyr V W hV hWV)))
      (by
        intro V hV x' a
        apply DirectSum.of_injective (β := R.sectionPieces V) (n + 1 + m)
        have hw : Scheme.Modules.Hom.app (tensorMul L (n + 1) m) V
              (Scheme.Modules.tmulRight (TauCeti.tensorPow L (n + 1)) (L := TauCeti.tensorPow L m) (yr V hV)
                (Scheme.Modules.tmulRight L x' a)) =
            Scheme.Modules.Hom.app (eqToHom (congrArg (TauCeti.tensorPow L)
                (Nat.add_comm m (n + 1)))) V
              (Scheme.Modules.tmulRight L
                (Scheme.Modules.Hom.app (TauCeti.tensorPowAddIso L n m).hom V
                  (Scheme.Modules.tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) (yr V hV) x')) a) := by
          rw [tensorMul_def]
          refine congrArg (Scheme.Modules.Hom.app (eqToHom (congrArg (TauCeti.tensorPow L)
            (Nat.add_comm m (n + 1)))) V) ?_
          rw [TauCeti.tensorPowAddIso_succ_hom]
          refine Eq.trans (congrArg (Scheme.Modules.Hom.app
            (L ◁ (TauCeti.tensorPowAddIso L n m).hom) V)
            (Scheme.Modules.associator_hom_app_tmulRight L (yr V hV) x' a)) ?_
          exact Scheme.Modules.whiskerLeft_app_tmulRight L _ _ a
        have htm : Scheme.Modules.Hom.app (tensorMul L n m) V
              (Scheme.Modules.tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) (yr V hV) x') =
            Scheme.Modules.Hom.app (eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm m n))) V
              (Scheme.Modules.Hom.app (TauCeti.tensorPowAddIso L n m).hom V
                (Scheme.Modules.tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) (yr V hV) x')) := by
          rw [tensorMul_def]
          rfl
        have hih : DirectSum.of (R.sectionPieces V) (m + n)
              (Scheme.Modules.Hom.app (tensorPowLaurentIso L (m + n)).hom V
                (Scheme.Modules.Hom.app (TauCeti.tensorPowAddIso L n m).hom V
                  (Scheme.Modules.tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) (yr V hV) x'))) =
            DirectSum.of (R.sectionPieces V) n
                (Scheme.Modules.Hom.app (tensorPowLaurentIso L n).hom V x') *
              DirectSum.of (R.sectionPieces V) m
                (Scheme.Modules.Hom.app (tensorPowLaurentIso L m).hom V (yr V hV)) := by
          refine (hcast V (m + n) (n + m) (Nat.add_comm m n) _).symm.trans ?_
          rw [← htm, ih V x' (yr V hV)]
          exact hmul V n m _ _
        change DirectSum.of (R.sectionPieces V) (n + 1 + m)
            (Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + 1 + m)).hom V
              (Scheme.Modules.Hom.app (tensorMul L (n + 1) m) V
                (Scheme.Modules.tmulRight (TauCeti.tensorPow L (n + 1)) (L := TauCeti.tensorPow L m) (yr V hV)
                  (Scheme.Modules.tmulRight L x' a)))) =
          DirectSum.of (R.sectionPieces V) (n + 1 + m)
            (Stacks.TensorPowerDivision.localMul L (n := ((n + 1 : ℕ) : ℤ)) (m := (m : ℤ))
              (Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + 1)).hom V
                (Scheme.Modules.tmulRight L x' a))
              (Scheme.Modules.Hom.app (tensorPowLaurentIso L m).hom V (yr V hV)))
        rw [hw]
        refine (hcast V (m + n + 1) (n + 1 + m) (Nat.add_comm m (n + 1)) _).trans ?_
        rw [hsucc (m + n) V _ a, hih, ← mul_assoc, ← hsucc n V x' a]
        exact (hmul V (n + 1) m _ _).symm)
      x
    have hy : yr U le_rfl = y :=
      ConcreteCategory.congr_hom ((TauCeti.tensorPow L m).presheaf.map_id (op U)) y
    change Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + 1 + m)).hom U
          (Scheme.Modules.Hom.app (tensorMul L (n + 1) m) U
            (Scheme.Modules.tmulRight (TauCeti.tensorPow L (n + 1)) (L := TauCeti.tensorPow L m) (yr U le_rfl) x)) =
        Stacks.TensorPowerDivision.localMul L (n := ((n + 1 : ℕ) : ℤ)) (m := (m : ℤ))
          (Scheme.Modules.Hom.app (tensorPowLaurentIso L (n + 1)).hom U x)
          (Scheme.Modules.Hom.app (tensorPowLaurentIso L m).hom U (yr U le_rfl)) at key
    rw [hy] at key
    exact key

/-- In degree zero the comparison of tensor powers sends `1` to the unit of the direct image
algebra. -/
theorem tensorPowLaurentIso_zero_app_one {X S : Scheme.{0}} (π : X ⟶ S) [QuasiCompact π]
    [QuasiSeparated π] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (V : S.Opens) :
    Scheme.Modules.Hom.app (tensorPowLaurentIso L 0).hom (π ⁻¹ᵁ V) (1 : Γ(X, π ⁻¹ᵁ V)) =
      (Stacks.RelativeAmple.directImageAlgebra π L).one V := by
  rfl

/-- The tensor map of the pushforward sends a pure tensor of sections to the same pure tensor
over the preimage. -/
theorem pushforward_μ_app_tmulRight {X S : Scheme.{0}} (π : X ⟶ S) (F G : X.Modules)
    (V : S.Opens) (a : Γ(F, π ⁻¹ᵁ V)) (b : Γ(G, π ⁻¹ᵁ V)) :
    Scheme.Modules.Hom.app (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) F G) V
        (Scheme.Modules.tmulRight ((Scheme.Modules.pushforward π).obj F)
          (L := (Scheme.Modules.pushforward π).obj G) (U := V) b a) =
      Scheme.Modules.tmulRight F (L := G) (U := π ⁻¹ᵁ V) b a := by
  have hk : ∀ (Y : Scheme.{0}) (F G : Y.Modules) (U : Y.Opens) (t : Γ(F, U)) (e : Γ(G, U)),
      letI := TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
      Scheme.Modules.tmulRight F e t =
        (Functor.LaxMonoidal.μ (SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) F G).app (op U) (t ⊗ₜ e) := by
    intro Y F G U t e
    letI := TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
    have h1 := Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight F e t
    have h2 := TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom Y.sheaf F G
    have h3 := TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app
      Y.sheaf (F.val ⊗ G.val)
    have h4 : Scheme.Modules.Hom.app (X := Y) (F.tensorUnderlyingIso G).hom U
          (Scheme.Modules.tmulRight F e t) =
        Scheme.Modules.Hom.app (X := Y) (F.tensorUnderlyingIso G).hom U
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) F G).app (op U) (t ⊗ₜ e)) :=
      h1.trans (congrArg (fun φ => (φ.app (op U)).hom (t ⊗ₜ e)) (h2.trans h3)).symm
    have hcancel : ∀ z : Γ(F ⊗ G, U),
        Scheme.Modules.Hom.app (X := Y) (F.tensorUnderlyingIso G).inv U
          (Scheme.Modules.Hom.app (X := Y) (F.tensorUnderlyingIso G).hom U z) = z := fun z =>
      congrArg (fun φ => Scheme.Modules.Hom.app (X := Y) φ U z)
        (F.tensorUnderlyingIso G).hom_inv_id
    exact (hcancel _).symm.trans ((congrArg
      (Scheme.Modules.Hom.app (X := Y) (F.tensorUnderlyingIso G).inv U) h4).trans (hcancel _))
  refine (congrArg (Scheme.Modules.Hom.app
    (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) F G) V) (hk S _ _ V a b)).trans ?_
  exact (SheafOfModules.pushforward_μ_app_tmul π.toRingCatSheafHom F G (op V) a b).trans
    (hk X F G (π ⁻¹ᵁ V) a b).symm

end HodgeAtoms.HilbertGraph
