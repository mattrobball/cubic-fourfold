module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk
import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Natural
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyPresheafComparison
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject

/-!
# Module-isolated bridge to Stacks coherence and proper pushforward theorems

`StacksFrontier` and `Oka` both define `SheafOfModules.IsCoherent`, and `StacksFrontier` and
`TauCeti` both define `HomologicalComplex.Acyclic.map`. Keeping all `StacksFrontier` imports
private to this Lean 4 `module` file exposes the Stacks results (Tags 087T, 02O4, 02O5, 02O6,
01F1, 03FD) in purely Mathlib terms (`IsQuasicoherent ∧ IsFiniteType` and `Module.Finite R M`
with an additive equivalence to `CategoryTheory.Sheaf.H`), avoiding any cross-library name clash
in downstream files that import `Oka` or `TauCeti`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

namespace HodgeAtoms.StacksBridge

universe u

/-- Pure-Mathlib bridge for Stacks Tag 087T: pushforward of a quasicoherent finite-type module
along a closed immersion into a locally Noetherian scheme is quasicoherent and of finite type. -/
public theorem stacks_closed_immersion_pushforward_qc_ft
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsLocallyNoetherian X]
    (G : Z.Modules) [G.IsQuasicoherent] [G.IsFiniteType] :
    ((Scheme.Modules.pushforward i).obj G).IsQuasicoherent ∧
      ((Scheme.Modules.pushforward i).obj G).IsFiniteType := by
  have _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have h1 : (Stacks.Root.SheafOfModules.IsCoherent G) ↔ G.IsQuasicoherent ∧ G.IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae Z G).out 1 2
  have _ : (Stacks.Root.SheafOfModules.IsCoherent G) := h1.mpr ⟨inferInstance, inferInstance⟩
  have hPush : (Stacks.Root.SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj G)) :=
    Stacks.AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion i G
  have h2 : (Stacks.Root.SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj G)) ↔
      ((Scheme.Modules.pushforward i).obj G).IsQuasicoherent ∧
        ((Scheme.Modules.pushforward i).obj G).IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X _).out 1 2
  exact h2.mp hPush

/-- Pure-Mathlib bridge for Stacks Tag 02O5 (degree 0): pushforward of a quasicoherent
finite-type module along a proper morphism over a locally Noetherian base is quasicoherent
and of finite type. -/
public theorem stacks_proper_pushforward_qc_ft
    {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent ∧
      ((Scheme.Modules.pushforward f).obj F).IsFiniteType := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hF_iff : (Stacks.Root.SheafOfModules.IsCoherent F) ↔ F.IsQuasicoherent ∧ F.IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X F).out 1 2
  have _ : (Stacks.Root.SheafOfModules.IsCoherent F) := hF_iff.mpr ⟨inferInstance, inferInstance⟩
  have hcoh : (Stacks.Root.SheafOfModules.IsCoherent ((Scheme.Modules.pushforward f).obj F)) :=
    Stacks.AlgebraicGeometry.ProperCoherenceWitness.isCoherent_pushforward f F
  have hS_iff : (Stacks.Root.SheafOfModules.IsCoherent ((Scheme.Modules.pushforward f).obj F)) ↔
      ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent ∧
        ((Scheme.Modules.pushforward f).obj F).IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae S _).out 1 2
  exact hS_iff.mp hcoh

/-- Pure-Mathlib bridge for Stacks Tag 02O5 (arbitrary degree `n`): higher direct images
`R^n f_* M` of a quasicoherent finite-type module along a proper morphism to a locally
Noetherian base are quasicoherent and of finite type. -/
public theorem stacks_proper_rightDerived_pushforward_qc_ft
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    [HasInjectiveResolutions X.Modules]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerived n).obj M).IsQuasicoherent ∧
      (((Scheme.Modules.pushforward f).rightDerived n).obj M).IsFiniteType := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hM_iff : (Stacks.Root.SheafOfModules.IsCoherent M) ↔ M.IsQuasicoherent ∧ M.IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X M).out 1 2
  have _ : (Stacks.Root.SheafOfModules.IsCoherent M) := hM_iff.mpr ⟨inferInstance, inferInstance⟩
  have hRnPlus : (Stacks.Root.SheafOfModules.IsCoherent (((Stacks.CategoryTheory.Functor.rightDerivedPlus (Scheme.Modules.pushforward f)) n).obj M)) :=
    Stacks.AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherent X Y f ‹_› ‹_› M ‹_› n
  have e := Stacks.CategoryTheory.rightDerivedPlusObjIso (Scheme.Modules.pushforward f) M n
  have hRnPlus_iff : (Stacks.Root.SheafOfModules.IsCoherent (((Stacks.CategoryTheory.Functor.rightDerivedPlus (Scheme.Modules.pushforward f)) n).obj M)) ↔
      (((Stacks.CategoryTheory.Functor.rightDerivedPlus (Scheme.Modules.pushforward f)) n).obj M).IsQuasicoherent ∧
        (((Stacks.CategoryTheory.Functor.rightDerivedPlus (Scheme.Modules.pushforward f)) n).obj M).IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae Y _).out 1 2
  obtain ⟨hqc, hft⟩ := hRnPlus_iff.mp hRnPlus
  exact ⟨(SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso e hqc,
    Stacks.SheafOfModules.isFiniteType_of_iso e⟩

/-- Pure-Mathlib bridge for Stacks Tags 02O6 + 01F1 + 03FD: for a proper morphism `f : X ⟶ Spec R`
over a Noetherian ring `R` and a quasicoherent finite-type module `F`, there is a finite `R`-module
`M` and an additive equivalence `M ≃+ H^i(X, F)` intertwining scalar multiplication by `r : R`
with `(Sheaf.functorH _ i).map (toSheaf.map (act r))`. -/
public theorem stacks_proper_cohomology_finite_over_spec
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (X : Type u)) AddCommGrpCat.{u})]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (i : ℕ)
    (act : R → (F ⟶ F))
    (hact : ∀ (r : R) (U : X.Opens) (x : F.val.obj (op U)),
      (act r).val.app (op U) x =
        (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
          (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) r)) • x) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M)
      (e : M ≃+ CategoryTheory.Sheaf.H ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i),
      ∀ (r : R) (m : M),
        e (r • m) = (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (X : Type u)) i).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map (act r)) (e m) := by
  have _ : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hF_iff : (Stacks.Root.SheafOfModules.IsCoherent F) ↔ F.IsQuasicoherent ∧ F.IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X F).out 1 2
  have _ : (Stacks.Root.SheafOfModules.IsCoherent F) := hF_iff.mpr ⟨inferInstance, inferInstance⟩
  have hfinΓ : Module.Finite Γ(Spec (.of R), ⊤) ((ModuleCat.restrictScalars f.appTop.hom).obj
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj F)) :=
    Stacks.AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology f F i
  let M : Type u :=
    ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj F
  let φ : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let modR : Module R M := Module.compHom M φ
  have hfinR : @Module.Finite R M _ _ modR := by
    let eR : R ≃+* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
    classical
    let _ : Module R M := modR
    obtain ⟨s, hs⟩ := hfinΓ.fg_top
    let equivM :
        ((ModuleCat.restrictScalars f.appTop.hom).obj
          (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj F) : Type u) ≃+ M :=
      AddEquiv.refl _
    refine ⟨⟨s.image equivM, ?_⟩⟩
    rw [eq_top_iff]
    intro m _
    have hm : equivM.symm m ∈ Submodule.span Γ(Spec (.of R), ⊤) (s : Set _) :=
      hs.symm ▸ Submodule.mem_top
    suffices ∀ x, x ∈ Submodule.span Γ(Spec (.of R), ⊤) (s : Set _) →
        equivM x ∈ Submodule.span R ((s.image equivM : Finset M) : Set M) by
      simpa using this (equivM.symm m) hm
    intro x hx
    refine Submodule.span_induction
      (fun y hy => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
      (by simp) (fun _ _ _ _ hx' hy' => by rw [map_add]; exact Submodule.add_mem _ hx' hy')
      (fun a y _ hy' => ?_) hx
    have ha : eR (eR.symm a) = a := eR.apply_symm_apply a
    have hsm : equivM (a • y) = (eR.symm a) • (equivM y) := by
      change f.appTop.hom a • (equivM y) = (φ (eR.symm a)) • (equivM y)
      have hφ : φ (eR.symm a) = f.appTop.hom a := by
        change f.appTop.hom (eR (eR.symm a)) = f.appTop.hom a
        rw [ha]
      rw [hφ]
    rw [hsm]
    exact Submodule.smul_mem _ (eR.symm a) hy'
  let J := Opens.grothendieckTopology (X : Type u)
  let α₁ := Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso X.ringCatSheaf ⊤ i
  let α₂ := Stacks.ModuleSheafCohomology.sectionsComparisonIso J X.ringCatSheaf ⊤ i
  let α₃ := Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (Stacks.Cohomology.SiteSections.nonempty_extFunctorObj_iso_rightDerived_sheafSections J ⊤ i).some.symm
  let α₄ := Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (Stacks.Cohomology.TerminalCohomology.functorHIso J ⊤
      (Stacks.Cohomology.TerminalCohomology.topIsTerminal (X := (X : Type u))) i)
  let α := α₁ ≪≫ α₂ ≪≫ α₃ ≪≫ α₄
  let e : M ≃+ CategoryTheory.Sheaf.H ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i :=
    (α.app F).addCommGroupIsoToAddEquiv
  refine ⟨M, inferInstance, modR, hfinR, e, ?_⟩
  intro r m
  let Y : Over (Spec (.of R)) := Over.mk f
  let hlin := Stacks.AlgebraicGeometry.modulesLinear R Y
  have hact_eq : act r =
      @SMul.smul R (F ⟶ F) (@Linear.homModule R _ Y.left.Modules _ _ hlin F F).toSMul r (𝟙 F) := by
    ext U x
    exact hact r U x
  have hsmul : (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).map
      (act r)).hom m = @SMul.smul R M modR.toSMul r m := by
    rw [hact_eq]
    exact Stacks.Cohomology.AffineComparison.rightDerived_map_baseSmul_hom Y F i r m
  have hnat := ConcreteCategory.congr_hom (α.hom.naturality (act r)) m
  change e (@SMul.smul R M modR.toSMul r m) = _
  rw [← hsmul]
  exact hnat

end HodgeAtoms.StacksBridge
