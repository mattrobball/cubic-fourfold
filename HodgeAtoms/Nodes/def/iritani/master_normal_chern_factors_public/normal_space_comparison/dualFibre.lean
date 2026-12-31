module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.Topology.Sheaves.Stalks

public section

open scoped TensorProduct AlgebraicGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- An `R`-linear functional on a `ℂ`-module compatible over `R`, with `ℂ` in the
image of `R`, is `ℂ`-linear; this identifies `R`-linear functionals with `ℂ`-linear ones. -/
noncomputable def dualEquivOfSurjectiveAlgebraMap {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [Algebra R ℂ] [IsScalarTower R ℂ M]
    (hφ : Function.Surjective (algebraMap R ℂ)) :
    (M →ₗ[R] ℂ) ≃ₗ[ℂ] Module.Dual ℂ M := by
  have hsmul : ∀ (f : M →ₗ[R] ℂ) (c : ℂ) (m : M), f (c • m) = c • f m := by
    intro f c m
    obtain ⟨r, rfl⟩ := hφ c
    show f ((algebraMap R ℂ r) • m) = (algebraMap R ℂ r) • f m
    rw [IsScalarTower.algebraMap_smul, map_smul]
    simp [Algebra.smul_def]
  let toDual : (M →ₗ[R] ℂ) →ₗ[ℂ] Module.Dual ℂ M :=
    { toFun := fun f => { f with map_smul' := hsmul f },
      map_add' := fun f g => LinearMap.ext fun m => rfl,
      map_smul' := fun c f => LinearMap.ext fun m => by simp }
  exact ⟨toDual, fun g => LinearMap.restrictScalars R g, fun f => by ext m; rfl,
    fun g => by ext m; rfl⟩

/-- Tensoring the dual with the residue field identifies, after base change, with the
dual of the tensor product, for a finite free module: the functional corresponding to
`t ⊗ a` sends `b ⊗ m` to `a * b * (t m)` cast to the residue field. -/
theorem exists_residueDualEquiv {R K M : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] :
    ∃ e : (K ⊗[R] Module.Dual R M) ≃ₗ[K] Module.Dual K (K ⊗[R] M),
      ∀ (t : Module.Dual R M) (a : K) (m : M) (b : K),
        e (a ⊗ₜ[R] t) (b ⊗ₜ[R] m) = a * b * algebraMap R K (t m) := by
  refine ⟨IsBaseChange.toDualBaseChange (TensorProduct.isBaseChange R M K), fun t a m b => ?_⟩
  have h1 : (b ⊗ₜ[R] m) = b • (TensorProduct.mk R K M 1 m) := by
    show b ⊗ₜ[R] m = b • (1 ⊗ₜ[R] m)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, IsBaseChange.toDualBaseChange_tmul, smul_eq_mul]
  ring

/-- The stalk of the unit sheaf at a point is the local ring, by identifying germs of
sections on both sides. -/
theorem exists_unitStalkLinearEquiv {X : Scheme} (x : X) :
    letI : Module (X.presheaf.stalk x)
      ((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).stalk x) :=
      Scheme.Modules.stalkModule _ _
    ∃ e : (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).stalk x
        ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x,
      ∀ (U : X.Opens) (hx : x ∈ U) (s : Γ(SheafOfModules.unit X.ringCatSheaf, U)),
        e (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx s) =
          X.presheaf.germ U x hx s := by
  let toOz : ↑(TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) →+
      ↑(X.presheaf.stalk x) :=
    TopCat.Presheaf.stalkLiftAddHom (F := (SheafOfModules.unit X.ringCatSheaf).val.presheaf)
      x (fun U hx => (X.presheaf.germ U x hx).hom.toAddMonoidHom) (by
        intro U V i hx m
        exact TopCat.Presheaf.germ_res_apply X.presheaf i x hx m)
  let forgetCR : CommRingCat ⥤ AddCommGrpCat :=
    (CategoryTheory.forget₂ CommRingCat RingCat) ⋙ (CategoryTheory.forget₂ RingCat AddCommGrpCat)
  let toUnitComp : ↑(TopCat.Presheaf.stalk (X.presheaf ⋙ forgetCR) x) →+
      ↑(TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
    TopCat.Presheaf.stalkLiftAddHom (F := X.presheaf ⋙ forgetCR)
      x (fun U hx => (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf
        U x hx).hom) (by
        intro U V i hx m
        show (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf
            U x hx) ((X.presheaf ⋙ forgetCR).map i.op m) =
          (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf
            V x (i.le hx)) m
        exact TopCat.Presheaf.germ_res_apply
          (SheafOfModules.unit X.ringCatSheaf).val.presheaf i x hx m)
  let isoStalk : ↑(X.presheaf.stalk x) →+
      ↑(TopCat.Presheaf.stalk (X.presheaf ⋙ forgetCR) x) :=
    (preservesColimitIso forgetCR
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom.hom
  let toUnit : ↑(X.presheaf.stalk x) →+
      ↑(TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
    toUnitComp.comp isoStalk
  have hiso : ∀ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)),
      isoStalk (X.presheaf.germ U x hx s) =
        TopCat.Presheaf.germ (X.presheaf ⋙ forgetCR) U x hx s := by
    intro U hx s
    show isoStalk (colimit.ι ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)
        (Opposite.op ⟨U, hx⟩) s) =
      colimit.ι ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ (X.presheaf ⋙ forgetCR))
        (Opposite.op ⟨U, hx⟩) s
    exact ConcreteCategory.congr_hom (ι_preservesColimitIso_hom forgetCR
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (Opposite.op ⟨U, hx⟩)) s
  have htoUnit_germ : ∀ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)),
      toUnit (X.presheaf.germ U x hx s) =
        TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx s := by
    intro U hx s
    show toUnitComp (isoStalk (X.presheaf.germ U x hx s)) =
      TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx s
    rw [hiso]
    exact TopCat.Presheaf.stalkLiftAddHom_germ _ _ _ _ _ _ _
  have htoOz_germ : ∀ (U : X.Opens) (hx : x ∈ U)
      (s : Γ(SheafOfModules.unit X.ringCatSheaf, U)),
      toOz (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx s) =
        X.presheaf.germ U x hx s :=
    fun U hx s => TopCat.Presheaf.stalkLiftAddHom_germ _ _ _ _ _ _ _
  letI : Module (X.presheaf.stalk x)
      ((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).stalk x) :=
    Scheme.Modules.stalkModule _ _
  have hsmul_unit : ∀ (r : X.presheaf.stalk x) (a : ↑(TopCat.Presheaf.stalk
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf x)),
      toOz (r • a) = r • toOz a := by
    intro r a
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
    obtain ⟨V, hxV, r0, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ r
    letI : Module Γ(X, (U ⊓ V : X.Opens))
        Γ(SheafOfModules.unit X.ringCatSheaf, (U ⊓ V : X.Opens)) :=
      ((SheafOfModules.unit X.ringCatSheaf).val.obj (Opposite.op (U ⊓ V))).isModule
    calc toOz ((X.presheaf.germ V x hxV r0) •
          (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hxU s))
        = toOz ((X.presheaf.germ (U ⊓ V) x ⟨hxU, hxV⟩
            ((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)).op) r0)) •
          (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf
            (U ⊓ V) x ⟨hxU, hxV⟩
            (((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
              (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)).op) s))) := by
          rw [← TopCat.Presheaf.germ_res_apply _
              (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)) x ⟨hxU, hxV⟩ r0,
            ← TopCat.Presheaf.germ_res_apply _
              (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)) x ⟨hxU, hxV⟩ s] <;> rfl
      _ = toOz (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf
            (U ⊓ V) x ⟨hxU, hxV⟩
            (((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)).op) r0) •
              (((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
                (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)).op) s))) :=
          congrArg toOz (Scheme.Modules.germ_smul (SheafOfModules.unit X.ringCatSheaf)
            x (U ⊓ V) ⟨hxU, hxV⟩ _ _).symm
      _ = X.presheaf.germ (U ⊓ V) x ⟨hxU, hxV⟩
            (((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)).op) r0) •
              (((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
                (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)).op) s)) :=
          htoOz_germ _ _ _
      _ = (X.presheaf.germ (U ⊓ V) x ⟨hxU, hxV⟩
            ((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)).op) r0)) •
          X.presheaf.germ (U ⊓ V) x ⟨hxU, hxV⟩
            ((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)).op) s) := by
          have hmul : (((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)).op) r0) •
                (((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
                  (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)).op) s) :
                Γ(X, (U ⊓ V : X.Opens))) =
              ((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)).op) r0) *
                (((X.presheaf.map (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)).op) s)) := rfl
          rw [hmul, map_mul, smul_eq_mul]
      _ = (X.presheaf.germ V x hxV r0) • toOz (TopCat.Presheaf.germ
            (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hxU s) := by
          rw [TopCat.Presheaf.germ_res_apply X.presheaf
              (homOfLE (show (U ⊓ V : X.Opens) ≤ V from inf_le_right)) x ⟨hxU, hxV⟩ r0,
            TopCat.Presheaf.germ_res_apply X.presheaf
              (homOfLE (show (U ⊓ V : X.Opens) ≤ U from inf_le_left)) x ⟨hxU, hxV⟩ s]
          congr 1
          exact (htoOz_germ U hxU s).symm

  have hleft : ∀ a : ↑(TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x),
      toUnit (toOz a) = a := by
    intro a
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
    exact (congrArg toUnit (htoOz_germ U hxU s)).trans (htoUnit_germ U hxU s)
  have hright : ∀ a : ↑(X.presheaf.stalk x), toOz (toUnit a) = a := by
    intro a
    obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
    exact (congrArg toOz (htoUnit_germ U hxU s)).trans (htoOz_germ U hxU s)
  letI : Module (X.presheaf.stalk x)
      ((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).stalk x) :=
    Scheme.Modules.stalkModule _ _
  let e : (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).stalk x
      ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
    ⟨{ toFun := toOz, map_add' := toOz.map_add', map_smul' := hsmul_unit }, toUnit, hleft, hright⟩
  exact ⟨e, fun U hx s => htoOz_germ U hx s⟩

end HodgeAtoms
