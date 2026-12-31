module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing

@[expose] public section

open AlgebraicGeometry

universe u

open CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules in
/-- A section that vanishes nowhere on `V` is the basis section of a rank-one trivialization of
the invertible sheaf over `V`. -/
theorem HodgeAtoms.exists_trivialization_generator_eq {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {V : X.Opens} (s : Γ(M, V))
    (h : V ≤ M.nonvanishingLocus s) :
    ∃ e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V,
      Scheme.Modules.trivializationGenerator M e = s := by
  let σ : (M.over V).sections :=
    ⟨fun W => (M.presheaf.map W.unop.hom.op s : Γ(M, W.unop.left)), by
      intro W W' f
      change M.presheaf.map f.unop.left.op (M.presheaf.map W.unop.hom.op s) =
        M.presheaf.map W'.unop.hom.op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl⟩
  let φ : SheafOfModules.unit (X.ringCatSheaf.over V) ⟶ M.over V :=
    (SheafOfModules.unitHomEquiv (M.over V)).symm σ
  have hφ1 (W : (Over V)ᵒᵖ) : φ.val.app W (1 : Γ(X, W.unop.left)) = σ.val W :=
    congrArg (fun q => q.val W) ((SheafOfModules.unitHomEquiv (M.over V)).apply_symm_apply σ)
  have hφ (W : (Over V)ᵒᵖ) (r : Γ(X, W.unop.left)) :
      φ.val.app W r = (r • (M.presheaf.map W.unop.hom.op s : Γ(M, W.unop.left))) := by
    have hr : r * (1 : Γ(X, W.unop.left)) = r := mul_one r
    exact (congrArg (fun y : Γ(X, W.unop.left) => φ.val.app W y) hr.symm).trans
      (((φ.val.app W).hom.map_smul r (1 : Γ(X, W.unop.left))).trans
        (congrArg (fun z : Γ(M, W.unop.left) => r • z) (hφ1 W)))
  have hiso : IsIso φ := by
    have hnat : IsIso ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map φ) := by
      refine (NatTrans.isIso_iff_isIso_app _).mpr fun W => ?_
      refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
      have hb := (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 V)).mp h W.unop.left W.unop.hom
      have hfun : (fun r : Γ(X, W.unop.left) => φ.val.app W r) =
          fun r : Γ(X, W.unop.left) =>
            r • M.presheaf.map (W.unop.hom ≫ 𝟙 V).op s := by
        funext r
        rw [hφ W r, Category.comp_id]
      change Function.Bijective (fun r : Γ(X, W.unop.left) => φ.val.app W r)
      rw [hfun]
      exact hb
    exact isIso_of_reflects_iso φ (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)
  let e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V :=
    TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over V) ≪≫ asIso φ
  refine ⟨e, ?_⟩
  have hinv : (Scheme.Modules.trivializationCoordinateIso M e).inv = φ := by
    simp [Scheme.Modules.trivializationCoordinateIso, e]
  change (Scheme.Modules.trivializationCoordinateIso M e).inv.val.app
    (op (Over.mk (𝟙 V))) (1 : Γ(X, V)) = s
  rw [hinv]
  refine (hφ1 (op (Over.mk (𝟙 V)))).trans ?_
  change M.presheaf.map (𝟙 V).op s = s
  simp

open CategoryTheory in
/-- A point lies in the nonvanishing locus of a global section of an invertible sheaf exactly when
the section restricts to the basis section of a rank-one trivialization near that point. -/
theorem HodgeAtoms.mem_nonvanishingLocus_iff_exists_trivialization {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (s : Γ(M, ⊤)) (y : X) :
    y ∈ M.nonvanishingLocus s ↔
      ∃ (V : X.Opens), y ∈ V ∧
        ∃ (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V),
          M.presheaf.map V.leTop.op s = Scheme.Modules.trivializationGenerator M e := by
  constructor
  · intro hy
    obtain ⟨e, he⟩ := HodgeAtoms.exists_trivialization_generator_eq M
      (M.presheaf.map (M.nonvanishingLocus s).leTop.op s)
      (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl)
    exact ⟨_, hy, e, he.symm⟩
  · rintro ⟨V, hyV, e, he⟩
    have hy : y ∈ M.nonvanishingLocus (M.presheaf.map V.leTop.op s) := by
      rw [he, Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact hyV
    rw [Scheme.Modules.nonvanishingLocus_map] at hy
    exact hy.2

open CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules in
/-- The pullback of a global section of an invertible sheaf can be nonvanishing only over the
nonvanishing locus of the section. -/
theorem HodgeAtoms.nonvanishingLocus_pullback_unit_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y E] (s : Γ(E, ⊤)) :
    ((Scheme.Modules.pullback f).obj E).nonvanishingLocus
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app ⊤ s) ≤
      f ⁻¹ᵁ E.nonvanishingLocus s := by
  intro x hx
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization E (f x)
  let iV : V ⟶ ⊤ := homOfLE le_top
  let g : Γ(E, V) := Scheme.Modules.trivializationGenerator E t
  have hV : V ≤ E.nonvanishingLocus g :=
    (Scheme.Modules.nonvanishingLocus_trivializationGenerator t).ge
  obtain ⟨b, hb⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hV
    (E.presheaf.map iV.op s)
  beta_reduce at hb
  have hY : Y.basicOpen b = V ⊓ E.nonvanishingLocus s :=
    Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus iV s hV hb
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E
  let H : X.Modules := (Scheme.Modules.pullback f).obj E
  let W : X.Opens := f ⁻¹ᵁ V
  let jW : W ⟶ ⊤ := homOfLE le_top
  have hηres : η.app V (E.presheaf.map iV.op s) = H.presheaf.map jW.op (η.app ⊤ s) := by
    have hnat := η.mapPresheaf.naturality_apply iV.op s
    simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
    exact hnat
  have hηsmul : (show Γ(H, W) from η.app V (b • g)) =
      (f.app V b) • (show Γ(H, W) from η.app V g) :=
    Scheme.Modules.Hom.app_smul η b _
  have hres : H.presheaf.map jW.op (show Γ(H, ⊤) from η.app ⊤ s) =
      (f.app V b) • (show Γ(H, W) from η.app V g) := by
    refine hηres.symm.trans ?_
    exact (congrArg (fun z => (show Γ(H, W) from η.app V z)) hb.symm).trans hηsmul
  have hl : H.nonvanishingLocus (H.presheaf.map jW.op (show Γ(H, ⊤) from η.app ⊤ s)) =
      W ⊓ H.nonvanishingLocus (show Γ(H, ⊤) from η.app ⊤ s) :=
    Scheme.Modules.nonvanishingLocus_map jW _
  rw [hres, Scheme.Modules.nonvanishingLocus_smul] at hl
  have hxb : x ∈ X.basicOpen (f.app V b) :=
    (hl.symm.le (show x ∈ W ⊓ _ from ⟨hxV, hx⟩)).1
  rw [← Scheme.preimage_basicOpen] at hxb
  have hmem : f x ∈ Y.basicOpen b := hxb
  rw [hY] at hmem
  exact hmem.2

/-- For a closed immersion of Noetherian schemes that is a homeomorphism on
underlying spaces, equality of line-bundle classes of `L` and `M` transfers
the affine-section-basis property from `X` to `Z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1"]
theorem HodgeAtoms.affine_section_basis_transfer_to_closed_subscheme
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hhomeo : IsHomeomorph i.base) [IsNoetherian Z] [IsNoetherian X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z)
    (hclass : TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk M)
    (hL : HodgeAtoms.HasAffineSectionBasis X L) :
    HodgeAtoms.HasAffineSectionBasis Z M := by
  intro W z hz
  let W' : X.Opens := ⟨i '' (W : Set Z), hhomeo.isOpenMap _ W.isOpen⟩
  obtain ⟨n, K, s, U, hn, hK, hU, hzU, hUW, hmem⟩ := hL W' (i z) ⟨z, hz, rfl⟩
  let K' : TauCeti.AlgebraicGeometry.InvertibleSheaf Z :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj K
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X K.obj := K.property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z K'.obj := K'.property
  let s' : Γ(K'.obj, ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app K.obj).app ⊤ s
  refine ⟨n, K', s', i ⁻¹ᵁ U, hn, ?_, hU.preimage i, hzU, ?_, ?_⟩
  · rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hK,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow, hclass]
  · intro y hy
    obtain ⟨w, hw, hwy⟩ := hUW hy
    exact hhomeo.injective hwy ▸ hw
  · intro y
    have hUeq : ∀ x : X, x ∈ U ↔ x ∈ K.obj.nonvanishingLocus s := fun x =>
      (hmem x).trans
        (HodgeAtoms.mem_nonvanishingLocus_iff_exists_trivialization K.obj s x).symm
    refine Iff.trans ?_
      (HodgeAtoms.mem_nonvanishingLocus_iff_exists_trivialization K'.obj s' y)
    refine (hUeq (i y)).trans ⟨fun h => ?_, fun h => ?_⟩
    · exact HodgeAtoms.le_nonvanishingLocus_pullback_unit i K.obj s h
    · exact HodgeAtoms.nonvanishingLocus_pullback_unit_le i K.obj s h

end
