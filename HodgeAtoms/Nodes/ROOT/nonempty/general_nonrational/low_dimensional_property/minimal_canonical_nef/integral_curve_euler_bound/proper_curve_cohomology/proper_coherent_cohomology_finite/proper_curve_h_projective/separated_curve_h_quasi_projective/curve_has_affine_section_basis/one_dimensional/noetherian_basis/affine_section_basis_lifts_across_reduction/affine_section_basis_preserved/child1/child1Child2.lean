module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.homeomorphic_closed_immersion_nilpotent_kernel
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import all TauCeti.AlgebraicGeometry.LineBundle.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory

universe u

/-- For a closed immersion of Noetherian schemes that is a homeomorphism on
underlying spaces, equality of line-bundle classes of `L` and `M` transfers
the affine-section-basis property from `Z` to `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child2"]
theorem HodgeAtoms.affine_section_basis_transfer_from_closed_subscheme
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hhomeo : IsHomeomorph i.base) [AlgebraicGeometry.IsNoetherian Z] [AlgebraicGeometry.IsNoetherian X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z)
    (hclass : TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk M)
    (hM : HodgeAtoms.HasAffineSectionBasis Z M) :
    HodgeAtoms.HasAffineSectionBasis X L := by
  have hnonvanishing :
      ∀ {S : Scheme.{u}} (K : TauCeti.AlgebraicGeometry.InvertibleSheaf S)
        (s : Γ(K.obj, ⊤)) (U : S.Opens),
        (∀ y : S, y ∈ U ↔
          ∃ (V : S.Opens), y ∈ V ∧
            ∃ (e : SheafOfModules.free (R := S.ringCatSheaf.over V) PUnit ≅ K.obj.over V),
              K.obj.presheaf.map V.leTop.op s =
                Scheme.Modules.trivializationGenerator K.obj e) ↔
          U = K.obj.nonvanishingLocus s := by
    intro S K s U
    have hpt : ∀ y : S,
        (∃ (V : S.Opens), y ∈ V ∧
          ∃ (e : SheafOfModules.free (R := S.ringCatSheaf.over V) PUnit ≅ K.obj.over V),
            K.obj.presheaf.map V.leTop.op s =
              Scheme.Modules.trivializationGenerator K.obj e) ↔
          y ∈ K.obj.nonvanishingLocus s := by
      intro y
      constructor
      · rintro ⟨V, hyV, e, he⟩
        have hloc := Scheme.Modules.nonvanishingLocus_map V.leTop s
        rw [he, Scheme.Modules.nonvanishingLocus_trivializationGenerator] at hloc
        have hmem : y ∈ V ⊓ K.obj.nonvanishingLocus s := hloc ▸ hyV
        exact hmem.2
      · intro hy
        let V : S.Opens := K.obj.nonvanishingLocus s
        have hbij : ∀ (W : Over V),
            Function.Bijective
              (fun r : Γ(S, W.left) ↦ r • K.obj.presheaf.map (W.hom ≫ V.leTop).op s) := fun W ↦
          (Scheme.Modules.le_nonvanishingLocus_iff s V.leTop).mp le_rfl W.left W.hom
        let eqv (W : Over V) : Γ(S, W.left) ≃ₗ[Γ(S, W.left)] Γ(K.obj, W.left) :=
          LinearEquiv.ofBijective
            { toFun := fun r ↦ r • K.obj.presheaf.map (W.hom ≫ V.leTop).op s
              map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _
              map_smul' := fun r₁ r₂ ↦ by simp [mul_smul] }
            (hbij W)
        let φapp (W : (Over V)ᵒᵖ) :
            (SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W ⟶
              (K.obj.over V).val.obj W :=
          letI : Module ↑((S.ringCatSheaf.over V).obj.obj W)
              ↑((SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W) :=
            ((SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W).isModule
          letI : Module ↑((S.ringCatSheaf.over V).obj.obj W)
              ↑((K.obj.over V).val.obj W) :=
            ((K.obj.over V).val.obj W).isModule
          ModuleCat.ofHom
            (X := (SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W)
            (Y := (K.obj.over V).val.obj W)
            { toFun := fun r ↦ (eqv W.unop) r
              map_add' := fun r₁ r₂ ↦ (eqv W.unop).map_add r₁ r₂
              map_smul' := fun r₁ r₂ ↦ (eqv W.unop).map_smul r₁ r₂ }
        let ψapp (W : (Over V)ᵒᵖ) :
            (K.obj.over V).val.obj W ⟶
              (SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W :=
          letI : Module ↑((S.ringCatSheaf.over V).obj.obj W)
              ↑((SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W) :=
            ((SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W).isModule
          letI : Module ↑((S.ringCatSheaf.over V).obj.obj W)
              ↑((K.obj.over V).val.obj W) :=
            ((K.obj.over V).val.obj W).isModule
          ModuleCat.ofHom
            (X := (K.obj.over V).val.obj W)
            (Y := (SheafOfModules.unit (S.ringCatSheaf.over V)).val.obj W)
            { toFun := fun m ↦ (eqv W.unop).symm m
              map_add' := fun m₁ m₂ ↦ (eqv W.unop).symm.map_add m₁ m₂
              map_smul' := fun r m ↦ (eqv W.unop).symm.map_smul r m }
        let φ : SheafOfModules.unit (S.ringCatSheaf.over V) ⟶ K.obj.over V :=
          { val :=
              { app := φapp
                naturality := fun {W₁ W₂} f ↦ by
                  refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
                  let r' : Γ(S, W₁.unop.left) := r
                  change S.presheaf.map f.unop.left.op r' •
                      K.obj.presheaf.map (W₂.unop.hom ≫ V.leTop).op s =
                    K.obj.presheaf.map f.unop.left.op
                      (r' • K.obj.presheaf.map (W₁.unop.hom ≫ V.leTop).op s)
                  rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
                  rfl } }
        let ψ : K.obj.over V ⟶ SheafOfModules.unit (S.ringCatSheaf.over V) :=
          { val :=
              { app := ψapp
                naturality := fun {W₁ W₂} f ↦ by
                  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
                  apply (eqv W₂.unop).injective
                  have h1 := ConcreteCategory.congr_hom
                    (φ.val.naturality f) ((eqv W₁.unop).symm m)
                  have h2 : K.obj.presheaf.map f.unop.left.op
                        ((eqv W₁.unop) ((eqv W₁.unop).symm m)) =
                      (eqv W₂.unop) (S.presheaf.map f.unop.left.op ((eqv W₁.unop).symm m)) :=
                    h1.symm
                  rw [(eqv W₁.unop).apply_symm_apply m] at h2
                  exact ((eqv W₂.unop).apply_symm_apply _).trans h2 } }
        let u : SheafOfModules.unit (S.ringCatSheaf.over V) ≅ K.obj.over V :=
          { hom := φ
            inv := ψ
            hom_inv_id := by
              apply SheafOfModules.hom_ext
              apply PresheafOfModules.hom_ext
              intro W
              refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
              exact (eqv W.unop).symm_apply_apply r
            inv_hom_id := by
              apply SheafOfModules.hom_ext
              apply PresheafOfModules.hom_ext
              intro W
              refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
              exact (eqv W.unop).apply_symm_apply m }
        let e : SheafOfModules.free (R := S.ringCatSheaf.over V) PUnit ≅ K.obj.over V :=
          TauCeti.SheafOfModules.freePUnitIsoUnit (S.ringCatSheaf.over V) ≪≫ u
        refine ⟨V, hy, e, ?_⟩
        apply (Scheme.Modules.trivializationCoordinate K.obj e (𝟙 V)).injective
        rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator,
          Scheme.Modules.trivializationCoordinate_apply]
        have hehom : (Scheme.Modules.trivializationCoordinateIso K.obj e).hom = u.inv := by
          simp [Scheme.Modules.trivializationCoordinateIso, e]
        rw [hehom]
        change (eqv (Over.mk (𝟙 V))).symm (K.obj.presheaf.map V.leTop.op s) = (1 : Γ(S, V))
        rw [LinearEquiv.symm_apply_eq]
        change K.obj.presheaf.map V.leTop.op s =
          (1 : Γ(S, V)) • K.obj.presheaf.map (𝟙 V ≫ V.leTop).op s
        simp
    constructor
    · intro h
      ext y
      exact (h y).trans (hpt y)
    · intro hU y
      rw [hU]
      exact (hpt y).symm
  have hiso_transfer :
      ∀ {A B : Scheme.{u}} (e : A ⟶ B) [IsIso e]
        (LB : TauCeti.AlgebraicGeometry.InvertibleSheaf B)
        (LA : TauCeti.AlgebraicGeometry.InvertibleSheaf A),
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback e
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk LB) =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk LA →
        HodgeAtoms.HasAffineSectionBasis A LA →
        HodgeAtoms.HasAffineSectionBasis B LB := by
    intro A B e _ LB LA hcls hA W x hx
    let f : B ⟶ A := inv e
    have hfe : f ≫ e = 𝟙 B := IsIso.inv_hom_id e
    have hef : e ≫ f = 𝟙 A := IsIso.hom_inv_id e
    have hfe_pt (y : B) : e.base (f.base y) = y := by
      rw [← Scheme.Hom.comp_apply, hfe]
      rfl
    have hef_pt (a : A) : f.base (e.base a) = a := by
      rw [← Scheme.Hom.comp_apply, hef]
      rfl
    have hxA : f.base x ∈ e ⁻¹ᵁ W := by
      show e.base (f.base x) ∈ W
      rwa [hfe_pt]
    obtain ⟨n, KA, sA, UA, hn, hKA, hUA_aff, hxUA, hUA_W, hUA_triv⟩ := hA (e ⁻¹ᵁ W) (f.base x) hxA
    have hUA_loc : UA = KA.obj.nonvanishingLocus sA := (hnonvanishing KA sA UA).mp hUA_triv
    let KBobj : B.Modules := (Scheme.Modules.restrictFunctor f).obj KA.obj
    have hKBiso : KBobj ≅ (Scheme.Modules.pullback f).obj KA.obj :=
      (Scheme.Modules.restrictFunctorIsoPullback f).app KA.obj
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B KBobj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B).prop_of_iso hKBiso.symm inferInstance
    let KB : TauCeti.AlgebraicGeometry.InvertibleSheaf B := ⟨KBobj, inferInstance⟩
    have hKB_mk : TauCeti.AlgebraicGeometry.LineBundleClass.mk KB =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk LB) ^ n := by
      have h1 : TauCeti.AlgebraicGeometry.LineBundleClass.mk KB =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj KA) :=
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr ⟨hKBiso⟩
      rw [h1, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hKA,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow, ← hcls,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hfe,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id]
    let sB : Γ(KB.obj, ⊤) :=
      (KA.obj.restrictAppIso f ⊤).inv
        (KA.obj.presheaf.map (homOfLE (le_top : f ''ᵁ (⊤ : B.Opens) ≤ ⊤)).op sA)
    let UB : B.Opens := f ⁻¹ᵁ UA
    have hUB_aff : IsAffineOpen UB := hUA_aff.preimage f
    have hxUB : x ∈ UB := hxUA
    have hUB_W : UB ≤ W := by
      intro y hy
      have hyW : f.base y ∈ e ⁻¹ᵁ W := hUA_W hy
      simpa [hfe_pt] using hyW
    have hUB_loc : UB = KB.obj.nonvanishingLocus sB := by
      have hiff : ∀ V : B.Opens, V ≤ KB.obj.nonvanishingLocus sB ↔ f ''ᵁ V ≤ UA := by
        intro V
        rw [hUA_loc, Scheme.Modules.le_nonvanishingLocus_iff sB V.leTop,
          Scheme.Modules.le_nonvanishingLocus_iff sA (homOfLE le_top : f ''ᵁ V ⟶ ⊤)]
        have hbij_eq : ∀ (W' : B.Opens) (j : W' ⟶ V),
            (Function.Bijective fun r : Γ(B, W') ↦
              r • KB.obj.presheaf.map (j ≫ V.leTop).op sB) ↔
            (Function.Bijective fun r : Γ(A, f ''ᵁ W') ↦
              r • KA.obj.presheaf.map (homOfLE (f.image_mono j.le) ≫ (homOfLE le_top)).op sA) := by
          intro W' j
          have hfun : (KA.obj.restrictAppIso f W').hom ∘
              (fun r : Γ(B, W') ↦ r • KB.obj.presheaf.map (j ≫ V.leTop).op sB) =
              (fun r : Γ(A, f ''ᵁ W') ↦
                r • KA.obj.presheaf.map (homOfLE (f.image_mono j.le) ≫ (homOfLE le_top)).op sA) ∘
                (f.appIso W').inv := by
            funext r
            dsimp only [Function.comp_apply]
            rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
            congr 1
            change (KA.obj.restrictAppIso f W').hom
                ((KA.obj.restrict f).presheaf.map (j ≫ V.leTop).op
                  ((KA.obj.restrictAppIso f ⊤).inv
                    (KA.obj.presheaf.map (homOfLE le_top).op sA))) = _
            rw [Scheme.Modules.map_restrictAppIso_hom_apply, Iso.inv_hom_id_apply,
              ← ConcreteCategory.comp_apply, ← Functor.map_comp]
            rfl
          have h1 : Function.Bijective (KA.obj.restrictAppIso f W').hom :=
            (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
          have h2 : Function.Bijective (f.appIso W').inv :=
            (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
          rw [← Function.Bijective.of_comp_iff' h1, hfun, Function.Bijective.of_comp_iff _ h2]
        constructor
        · intro h W'' j''
          let W' : B.Opens := f ⁻¹ᵁ W''
          have hW'eq : f ''ᵁ W' = W'' := by
            ext a
            constructor
            · rintro ⟨b, hb, rfl⟩
              exact hb
            · intro ha
              refine ⟨e.base a, ?_, hef_pt a⟩
              show f.base (e.base a) ∈ W''
              rwa [hef_pt]
          have hW'le : W' ≤ V := by
            intro b hb
            have hfb : f.base b ∈ f ''ᵁ V := j''.le hb
            rcases hfb with ⟨b', hb', hbb'⟩
            have : b' = b := by
              have := congrArg e.base hbb'
              simpa [hfe_pt] using this
            rwa [← this]
          have hres := (hbij_eq W' (homOfLE hW'le)).mp (h W' (homOfLE hW'le))
          have hjeq : ∀ {U₁ U₂ : A.Opens} (h1 : U₁ = U₂) (j1 : U₁ ⟶ f ''ᵁ V) (j2 : U₂ ⟶ f ''ᵁ V),
              Function.Bijective (fun r : Γ(A, U₁) ↦
                r • KA.obj.presheaf.map (j1 ≫ homOfLE le_top).op sA) →
              Function.Bijective (fun r : Γ(A, U₂) ↦
                r • KA.obj.presheaf.map (j2 ≫ homOfLE le_top).op sA) := by
            rintro U₁ _ rfl j1 j2 hb
            exact hb
          exact hjeq hW'eq (homOfLE (f.image_mono hW'le)) j'' hres
        · intro h W' j
          exact (hbij_eq W' j).mpr (h (f ''ᵁ W') (homOfLE (f.image_mono j.le)))
      ext y
      have : (y ∈ KB.obj.nonvanishingLocus sB) ↔ (y ∈ UB) := by
        constructor
        · intro hy
          have hle := (hiff (KB.obj.nonvanishingLocus sB)).mp le_rfl
          exact hle ⟨y, hy, rfl⟩
        · intro hy
          have hle : f ''ᵁ UB ≤ UA := by
            rintro _ ⟨z, hz, rfl⟩
            exact hz
          exact (hiff UB).mpr hle hy
      exact this.symm
    exact ⟨n, KB, sB, UB, hn, hKB_mk, hUB_aff, hxUB, hUB_W,
      (hnonvanishing KB sB UB).mpr hUB_loc⟩
  have hsq_affine :
      ∀ {A B : Scheme.{u}} (j : A ⟶ B) [IsClosedImmersion j]
        [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B],
        j.ker ^ 2 = ⊥ → IsAffine A → IsAffine B := by
    intro A B j _ _ _ hj2 hA
    have hann : ∀ U : B.affineOpens,
        j.ker.ideal U ≤ Module.annihilator Γ(B, U) Γ(j.ker.sheaf, U) := by
      intro U r hr
      rw [Module.mem_annihilator]
      intro m
      apply j.ker.sheafι_app_injective U
      let y : Γ(B, U) := j.ker.sheafι.app U m
      have hsmul : (j.ker.sheafι.app U (r • m) : Γ(B, U)) = r * y :=
        (j.ker.sheafι.val.app (op U.val)).hom.map_smul r m
      rw [hsmul, map_zero]
      have hm : y ∈ j.ker.ideal U := by
        rw [← j.ker.sections_eq_ideal U]
        exact j.ker.sheafι_app_mem U m
      have hmul : r * y ∈ (j.ker ^ 2).ideal U := by
        have hsq : (j.ker ^ 2).ideal U = j.ker.ideal U * j.ker.ideal U := by
          rw [sq]
          rfl
        rw [hsq]
        exact Ideal.mul_mem_mul hr hm
      rw [hj2] at hmul
      change r * y = 0
      exact Ideal.mem_bot.mp hmul
    have hiso_unit :
        IsIso ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app j.ker.sheaf) :=
      Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator j j.ker.sheaf hann
    let e_sheaf : j.ker.sheaf ≅
        (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj j.ker.sheaf) :=
      asIso ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app j.ker.sheaf)
    have hH1_A : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback j).obj j.ker.sheaf) 1) :=
      Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ 0
    have hH1 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology j.ker.sheaf 1) := by
      let e1 := (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor B 1).mapIso e_sheaf ≪≫
        TauCeti.AlgebraicGeometry.cohomologyPushforwardIso j _ 1
      exact e1.addCommGroupIsoToAddEquiv.toEquiv.subsingleton
    have hsurj_sub : Function.Surjective j.ker.subschemeι.appTop := by
      have h := TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective
        j.ker.shortExact_toPushforwardSubscheme hH1
      intro y
      obtain ⟨x, hx⟩ := h y
      refine ⟨x, ?_⟩
      change j.ker.subschemeι.app ⊤ x = y
      exact (Scheme.IdealSheafData.toPushforwardSubscheme_app j.ker x).symm.trans hx
    have hiso_toImage : IsIso j.toImage := by
      have : IsClosedImmersion j.toImage := by
        have : IsClosedImmersion (j.toImage ≫ j.imageι) := by
          simpa [Scheme.Hom.toImage_imageι] using (inferInstance : IsClosedImmersion j)
        exact IsClosedImmersion.of_comp_isClosedImmersion j.toImage j.imageι
      refine IsClosedImmersion.isIso_iff_ker_eq_bot.mpr ?_
      have h1 := Scheme.Hom.comap_ker_comp_of_isClosedImmersion j.toImage j.imageι
      rw [j.toImage_imageι] at h1
      rw [← h1]
      have h2 : j.ker = j.imageι.ker := (Scheme.IdealSheafData.ker_subschemeι (I := j.ker)).symm
      rw [h2]
      exact Scheme.Hom.comap_ker_self j.imageι
    have hcomp_top : j.appTop = j.ker.subschemeι.appTop ≫ j.toImage.appTop := by
      rw [← Scheme.Hom.comp_appTop, j.toImage_imageι]
    have : IsIso j.toImage.appTop := inferInstanceAs (IsIso (Scheme.Γ.map j.toImage.op))
    have hbij_toImage : Function.Bijective j.toImage.appTop :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    have hsurj_top : Function.Surjective j.appTop := by
      rw [hcomp_top]
      exact hbij_toImage.2.comp hsurj_sub
    have hj_surj : Function.Surjective j.base := by
      intro y
      have hsup : j.ker.support = ⊤ := by
        have h1 : (j.ker ^ 2).support = j.ker.support :=
          Scheme.IdealSheafData.support_pow (I := j.ker) 2 (by norm_num)
        rw [← h1, hj2, Scheme.IdealSheafData.support_bot]
      have hrange : Set.range j.base = (j.ker.support : Set B) := by
        have hcl : closure (Set.range j.base) = Set.range j.base :=
          j.isClosedEmbedding.isClosed_range.closure_eq
        rw [← hcl]
        exact (Scheme.Hom.support_ker j).symm
      rw [← Set.mem_range, hrange, hsup]
      trivial
    have hpt (a : A) : ∃ (V : B.Opens) (_ : IsAffineOpen V) (f : Γ(A, ⊤)) (g : Γ(B, ⊤)),
        j.appTop g = f ∧ a ∈ A.basicOpen f ∧ A.basicOpen f ≤ j ⁻¹ᵁ V := by
      obtain ⟨V, hV, hjV, -⟩ :=
        exists_isAffineOpen_mem_and_subset (U := (⊤ : B.Opens)) (TopologicalSpace.Opens.mem_top (j.base a))
      obtain ⟨f, hfV, haf⟩ :=
        (isAffineOpen_top A).exists_basicOpen_le (V := j ⁻¹ᵁ V) ⟨a, hjV⟩ (TopologicalSpace.Opens.mem_top a)
      obtain ⟨g, hg⟩ := hsurj_top f
      exact ⟨V, hV, f, g, hg, haf, hfV⟩
    choose V hV f g hgf haf hfV using hpt
    have hbasic_aff : ∀ r ∈ Set.range g, IsAffineOpen (B.basicOpen r) := by
      rintro _ ⟨a, rfl⟩
      have hle : B.basicOpen (g a) ≤ V a := by
        intro y hy
        obtain ⟨a', rfl⟩ := hj_surj y
        have ha' : a' ∈ A.basicOpen (f a) := by
          rw [← hgf a]
          have hpre := Scheme.preimage_basicOpen j (g a)
          have hmem : a' ∈ j ⁻¹ᵁ B.basicOpen (g a) := hy
          rwa [hpre] at hmem
        exact hfV a ha'
      have hres : B.basicOpen (B.presheaf.map (V a).leTop.op (g a)) = B.basicOpen (g a) := by
        rw [Scheme.basicOpen_res, inf_eq_right.mpr hle]
      rw [← hres]
      exact (hV a).basicOpen _
    have hspan_A : Ideal.span (Set.range f) = ⊤ := by
      rw [← (isAffineOpen_top A).iSup_basicOpen_eq_self_iff]
      apply top_unique
      intro a _
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f a, a, rfl⟩, haf a⟩
    have hspan_B : Ideal.span (Set.range g) = ⊤ := by
      have hmap : Ideal.map j.appTop.hom (Ideal.span (Set.range g)) = ⊤ := by
        rw [Ideal.map_span, ← Set.range_comp]
        have hcomp : j.appTop.hom ∘ g = f := funext hgf
        rw [hcomp, hspan_A]
      have h1mem : (1 : Γ(A, ⊤)) ∈ Ideal.map j.appTop.hom (Ideal.span (Set.range g)) := by
        rw [hmap]
        trivial
      obtain ⟨x, hxI, hx1⟩ :=
        (Ideal.mem_map_iff_of_surjective j.appTop.hom hsurj_top).mp h1mem
      let ε : Γ(B, ⊤) := 1 - x
      have hε_ker : j.appTop ε = 0 := by
        simp [ε, hx1]
      have hε2 : ε ^ 2 = 0 := by
        refine B.IsSheaf.section_ext fun y _ ↦ ?_
        obtain ⟨W, hW, hyW, -⟩ :=
          exists_isAffineOpen_mem_and_subset (U := (⊤ : B.Opens)) (TopologicalSpace.Opens.mem_top y)
        refine ⟨W, le_top, hyW, ?_⟩
        rw [map_zero]
        have hε_sec : ε ∈ j.ker.sections ⊤ := by
          rw [Scheme.IdealSheafData.mem_sections_iff]
          apply hbij_toImage.1
          change j.toImage.appTop (j.ker.subschemeι.appTop ε) = j.toImage.appTop 0
          rw [map_zero]
          have : j.toImage.appTop (j.ker.subschemeι.appTop ε) = j.appTop ε := by
            rw [hcomp_top]
            rfl
          exact this.trans hε_ker
        have hWker : B.presheaf.map W.leTop.op ε ∈ j.ker.ideal ⟨W, hW⟩ := by
          rw [← j.ker.sections_eq_ideal ⟨W, hW⟩]
          exact j.ker.map_mem_sections W.leTop hε_sec
        have hmul : B.presheaf.map W.leTop.op (ε ^ 2) ∈ (j.ker ^ 2).ideal ⟨W, hW⟩ := by
          have hsq : (j.ker ^ 2).ideal ⟨W, hW⟩ = j.ker.ideal ⟨W, hW⟩ * j.ker.ideal ⟨W, hW⟩ := by
            rw [sq]
            rfl
          rw [hsq, map_pow, sq]
          exact Ideal.mul_mem_mul hWker hWker
        rw [hj2] at hmul
        exact Ideal.mem_bot.mp hmul
      have h1B : (1 : Γ(B, ⊤)) ∈ Ideal.span (Set.range g) := by
        have hmul : (1 + ε) * x = 1 := by
          have hx_eq : x = 1 - ε := by simp [ε]
          rw [hx_eq]
          have : (1 + ε) * (1 - ε) = 1 - ε ^ 2 := by ring
          rw [this, hε2, sub_zero]
        rw [← hmul]
        exact Ideal.mul_mem_left _ (1 + ε) hxI
      exact Ideal.eq_top_of_isUnit_mem _ h1B isUnit_one
    exact isAffine_of_isAffineOpen_basicOpen (Set.range g) hspan_B hbasic_aff
  have hsq_lift :
      ∀ {A B : Scheme.{u}} (j : A ⟶ B) [IsClosedImmersion j]
        [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B],
        j.ker ^ 2 = ⊥ →
        ∀ (LB : TauCeti.AlgebraicGeometry.InvertibleSheaf B)
          (s : Γ(((Scheme.Modules.pullback j).obj LB.obj), ⊤))
          (U : B.Opens),
          IsAffineOpen U →
          j ⁻¹ᵁ U = ((Scheme.Modules.pullback j).obj LB.obj).nonvanishingLocus s →
          ∃ (n : ℕ) (K : TauCeti.AlgebraicGeometry.InvertibleSheaf B)
            (t : Γ(K.obj, ⊤)),
            1 ≤ n ∧
              TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk LB) ^ n ∧
              K.obj.nonvanishingLocus t = U := by
    classical
    intro A B j _ _ _ hj2 LB s U hU_aff hU_eq
    let pb (W : B.Opens) := j.pullbackSections LB.obj W
    have hpb_nat : ∀ {W₁ W₂ : B.Opens} (k : W₂ ⟶ W₁) (x : Γ(LB.obj, W₁)),
        pb W₂ (LB.obj.presheaf.map k.op x) =
          ((Scheme.Modules.pullback j).obj LB.obj).presheaf.map (homOfLE (j.preimage_mono k.le)).op
            (pb W₁ x) := fun k x ↦
      (j.pullbackSections_restrict LB.obj _ k x).symm
    have hpb_smul : ∀ {W : B.Opens} (r : Γ(B, W)) (x : Γ(LB.obj, W)),
        pb W (r • x) = j.app W r • pb W x := fun r x ↦
      map_smulₛₗ (j.pullbackSections LB.obj _) r x
    -- Surjectivity of `pb W` on every affine open `W` of `B`.
    have hpb_surj : ∀ {W : B.Opens}, IsAffineOpen W → Function.Surjective (pb W) := by
      intro W hW
      have hV : IsAffineOpen (j ⁻¹ᵁ W) := hW.preimage j
      let _ : Algebra Γ(B, W) Γ(A, j ⁻¹ᵁ W) := (j.app W).hom.toAlgebra
      let e := j.pullbackSectionsEquiv LB.obj hW hV
      have hmk_surj : Function.Surjective (TensorProduct.mk Γ(B, W) Γ(A, j ⁻¹ᵁ W) Γ(LB.obj, W) 1) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a m =>
          obtain ⟨r, hr⟩ := j.app_surjective W hW a
          refine ⟨r • m, ?_⟩
          change (1 : Γ(A, j ⁻¹ᵁ W)) ⊗ₜ[Γ(B, W)] (r • m) = a ⊗ₜ[Γ(B, W)] m
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          exact congrArg (· ⊗ₜ[Γ(B, W)] m) hr
        | add x y hx hy =>
          obtain ⟨mx, rfl⟩ := hx
          obtain ⟨my, rfl⟩ := hy
          exact ⟨mx + my, map_add _ _ _⟩
      have hkey : e.symm ∘ j.pullbackSections LB.obj W =
          TensorProduct.mk Γ(B, W) Γ(A, j ⁻¹ᵁ W) Γ(LB.obj, W) 1 :=
        funext fun m ↦ j.pullbackSectionsEquiv_symm_pullbackSections LB.obj hW hV m
      intro y
      obtain ⟨m, hm⟩ := hmk_surj (e.symm y)
      refine ⟨m, e.symm.injective ?_⟩
      exact (congrFun hkey m).trans hm
    -- Surjectivity of `j.base`.
    have hj_surj : Function.Surjective j.base := by
      intro y
      have hsup : j.ker.support = ⊤ := by
        have h1 : (j.ker ^ 2).support = j.ker.support :=
          Scheme.IdealSheafData.support_pow (I := j.ker) 2 (by norm_num)
        rw [← h1, hj2, Scheme.IdealSheafData.support_bot]
      have hrange : Set.range j.base = (j.ker.support : Set B) := by
        have hcl : closure (Set.range j.base) = Set.range j.base :=
          j.isClosedEmbedding.isClosed_range.closure_eq
        rw [← hcl]
        exact (Scheme.Hom.support_ker j).symm
      rw [← Set.mem_range, hrange, hsup]
      trivial
    -- Pulling back a local basis section stays a local basis section.
    have hpb_nonvan : ∀ {W : B.Opens} (e : Γ(LB.obj, W)),
        W ≤ LB.obj.nonvanishingLocus e →
        j ⁻¹ᵁ W ≤ ((Scheme.Modules.pullback j).obj LB.obj).nonvanishingLocus (pb W e) := by
      intro W e he a ha
      rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem ha, Submodule.span_singleton_eq_top_iff]
      intro m_a
      obtain ⟨O, haO, m, rfl⟩ := ((Scheme.Modules.pullback j).obj LB.obj).presheaf.exists_germ_eq m_a
      obtain ⟨OB_set, hOB_open, hOB_eq⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp O.isOpen
      let OB : B.Opens := ⟨OB_set, hOB_open⟩
      have hja_mem : j.base a ∈ OB ⊓ W :=
        ⟨show a ∈ j.base ⁻¹' OB_set by rw [hOB_eq]; exact haO, ha⟩
      obtain ⟨W', hW'_aff, hjaW', hW'le⟩ := exists_isAffineOpen_mem_and_subset hja_mem
      have hW'O : j ⁻¹ᵁ W' ≤ O := fun a' ha' ↦
        show a' ∈ (O : Set A) by rw [← hOB_eq]; exact (hW'le ha').1
      have hW'W : W' ≤ W := fun y hy ↦ (hW'le hy).2
      obtain ⟨y, hy⟩ := hpb_surj hW'_aff
        (((Scheme.Modules.pullback j).obj LB.obj).presheaf.map (homOfLE hW'O).op m)
      have hW'e : W' ≤ LB.obj.nonvanishingLocus (LB.obj.presheaf.map (homOfLE hW'W).op e) := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl (hW'W.trans he)
      obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hW'e y
      beta_reduce at hr
      have haW' : a ∈ j ⁻¹ᵁ W' := hjaW'
      refine ⟨A.presheaf.germ (j ⁻¹ᵁ W') a haW' (j.app W' r), ?_⟩
      rw [← TopCat.Presheaf.germ_res_apply ((Scheme.Modules.pullback j).obj LB.obj).presheaf
          (homOfLE (j.preimage_mono hW'W)) _ haW',
        ← TopCat.Presheaf.germ_res_apply ((Scheme.Modules.pullback j).obj LB.obj).presheaf
          (homOfLE hW'O) _ haW',
        ← AlgebraicGeometry.Scheme.Modules.germ_smul]
      congr 1
      rw [← hpb_nat (homOfLE hW'W) e, ← hpb_smul r, hr, hy]
    -- Product of any two elements killed by `j.app W` is zero!
    have hker_mul : ∀ {W : B.Opens} {x y : Γ(B, W)},
        j.app W x = 0 → j.app W y = 0 → x * y = 0 := by
      intro W x y hx hy
      refine B.IsSheaf.section_ext fun p hp ↦ ?_
      obtain ⟨W', hW'_aff, hpW', hW'W⟩ := exists_isAffineOpen_mem_and_subset hp
      have hW'W' : W' ≤ W := hW'W
      refine ⟨W', hW'W', hpW', ?_⟩
      rw [map_zero, map_mul]
      have hmem : ∀ z : Γ(B, W), j.app W z = 0 → B.presheaf.map (homOfLE hW'W').op z ∈ j.ker.ideal ⟨W', hW'_aff⟩ := by
        intro z hz
        rw [j.ker_apply ⟨W', hW'_aff⟩, RingHom.mem_ker]
        have hnat := ConcreteCategory.congr_hom (j.naturality (homOfLE hW'W').op) z
        change j.app W' (B.presheaf.map (homOfLE hW'W').op z) = 0
        rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply, hz, map_zero]
      have hmul : B.presheaf.map (homOfLE hW'W').op x * B.presheaf.map (homOfLE hW'W').op y ∈
          (j.ker ^ 2).ideal ⟨W', hW'_aff⟩ := by
        have hsq : (j.ker ^ 2).ideal ⟨W', hW'_aff⟩ =
            j.ker.ideal ⟨W', hW'_aff⟩ * j.ker.ideal ⟨W', hW'_aff⟩ := by
          rw [sq]
          rfl
        rw [hsq]
        exact Ideal.mul_mem_mul (hmem x hx) (hmem y hy)
      rw [hj2] at hmul
      exact Ideal.mem_bot.mp hmul
    -- Pure ring-algebra helpers for square-zero perturbations.
    have hring_binom : ∀ {R : Type u} [CommRing R] (x δ : R), δ * δ = 0 →
        ∀ n : ℕ, (x + δ) ^ (n + 1) = x ^ (n + 1) + ((n + 1 : ℕ) : R) * x ^ n * δ := by
      intro R _ x δ hδ n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        have h1 : (x ^ (n + 1) + ↑(n + 1) * x ^ n * δ) * (x + δ) =
            x ^ (n + 1) * x + (↑(n + 1) + 1) * (x ^ n * x) * δ + ↑(n + 1) * x ^ n * (δ * δ) := by
          ring
        rw [h1, hδ, mul_zero, add_zero, ← pow_succ, ← pow_succ]
        push_cast
        ring
    have hring_kill : ∀ {R : Type u} [CommRing R] (x δ y : R), δ * y = 0 →
        ∀ m : ℕ, (x + δ) ^ m * y = x ^ m * y := by
      intro R _ x δ y hδy m
      induction m with
      | zero => simp
      | succ m ih =>
        calc (x + δ) ^ (m + 1) * y = (x + δ) ^ m * (x * y + δ * y) := by ring
          _ = x * ((x + δ) ^ m * y) := by rw [hδy, add_zero]; ring
          _ = x * (x ^ m * y) := by rw [ih]
          _ = x ^ (m + 1) * y := by ring
    -- Step 1: Finite affine trivializing cover `(V_k, e_k)` of `B`.
    have hloc_cov (y : B) : ∃ (V : B.Opens) (e : Γ(LB.obj, V)),
        IsAffineOpen V ∧ y ∈ V ∧ V ≤ LB.obj.nonvanishingLocus e := by
      obtain ⟨V₀, t₀, hyV₀⟩ := Scheme.Modules.exists_mem_trivialization LB.obj y
      obtain ⟨V, hV_aff, hyV, hVV₀⟩ := exists_isAffineOpen_mem_and_subset hyV₀
      have hVV₀' : V ≤ V₀ := hVV₀
      refine ⟨V, LB.obj.presheaf.map (homOfLE hVV₀').op (Scheme.Modules.trivializationGenerator LB.obj t₀),
        hV_aff, hyV, ?_⟩
      rw [Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact le_inf le_rfl hVV₀'
    choose V₀ e₀ hV₀_aff hyV₀ hV₀e using hloc_cov
    obtain ⟨T, hT⟩ := (isCompact_univ (h := ‹AlgebraicGeometry.IsNoetherian B›.toCompactSpace)).elim_finite_subcover
      (fun y : B ↦ (V₀ y : Set B))
      (fun y ↦ (V₀ y).isOpen) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyV₀ y⟩)
    let ι := T
    let V (k : ι) : B.Opens := V₀ k.val
    let e (k : ι) : Γ(LB.obj, V k) := e₀ k.val
    have hV_aff (k : ι) : IsAffineOpen (V k) := hV₀_aff k.val
    have hVe (k : ι) : V k ≤ LB.obj.nonvanishingLocus (e k) := hV₀e k.val
    have hV_cov : (⊤ : B.Opens) ≤ ⨆ k : ι, V k := fun y _ ↦ by
      obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨k, hk⟩, hyk⟩
    -- Step 2: Lift `s|_{j ⁻¹ᵁ U}` to `tU : Γ(LB.obj, U)`, and `s|_{j ⁻¹ᵁ V k}` to `t_k = f_k • e_k`.
    obtain ⟨tU, htU⟩ := hpb_surj hU_aff
      (((Scheme.Modules.pullback j).obj LB.obj).presheaf.map (j ⁻¹ᵁ U).leTop.op s)
    have hlift_V (k : ι) : ∃ f : Γ(B, V k),
        pb (V k) (f • e k) =
          ((Scheme.Modules.pullback j).obj LB.obj).presheaf.map (j ⁻¹ᵁ V k).leTop.op s := by
      obtain ⟨tk, htk⟩ := hpb_surj (hV_aff k)
        (((Scheme.Modules.pullback j).obj LB.obj).presheaf.map (j ⁻¹ᵁ V k).leTop.op s)
      obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hVe k) tk
      beta_reduce at hf
      exact ⟨f, hf.symm ▸ htk⟩
    choose f hf using hlift_V
    -- Step 3: `B.basicOpen (f k) = V k ⊓ U` for every `k`.
    have hDf (k : ι) : B.basicOpen (f k) = V k ⊓ U := by
      have hAf : A.basicOpen (j.app (V k) (f k)) = (j ⁻¹ᵁ V k) ⊓ (j ⁻¹ᵁ U) := by
        rw [hU_eq]
        refine Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (j ⁻¹ᵁ V k).leTop s
          (hpb_nonvan (e k) (hVe k)) ?_
        rw [← hpb_smul (f k) (e k), hf k]
      ext y
      obtain ⟨a, rfl⟩ := hj_surj y
      have h1 : j.base a ∈ B.basicOpen (f k) ↔ a ∈ A.basicOpen (j.app (V k) (f k)) := by
        rw [← Scheme.preimage_basicOpen j (f k)]
        rfl
      change j.base a ∈ B.basicOpen (f k) ↔ j.base a ∈ V k ⊓ U
      rw [h1, hAf]
      rfl
    -- Step 4: On `B.basicOpen (f k) = V k ⊓ U`, write `f k • e k - tU = ε_k • e_k` and clear denominators.
    have hclear (k : ι) : ∃ (m : ℕ) (c : Γ(B, V k)),
        j.app (V k) c = 0 ∧
        B.presheaf.map (homOfLE (B.basicOpen_le (f k))).op c •
            LB.obj.presheaf.map (homOfLE (B.basicOpen_le (f k))).op (e k) =
          B.presheaf.map (homOfLE (B.basicOpen_le (f k))).op (f k ^ m) •
            (LB.obj.presheaf.map (homOfLE (B.basicOpen_le (f k))).op (f k • e k) -
              LB.obj.presheaf.map (homOfLE ((hDf k).le.trans inf_le_right)).op tU) := by
      let D : B.Opens := B.basicOpen (f k)
      have hDV : D ≤ V k := B.basicOpen_le (f k)
      have hDU : D ≤ U := (hDf k).le.trans inf_le_right
      have hDe : D ≤ LB.obj.nonvanishingLocus (LB.obj.presheaf.map (homOfLE hDV).op (e k)) := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl (hDV.trans (hVe k))
      let diff : Γ(LB.obj, D) :=
        LB.obj.presheaf.map (homOfLE hDV).op (f k • e k) -
          LB.obj.presheaf.map (homOfLE hDU).op tU
      obtain ⟨ε, hε⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hDe diff
      beta_reduce at hε
      have hε_ker : j.app D ε = 0 := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          (hpb_nonvan _ hDe)
        beta_reduce
        rw [zero_smul, ← hpb_smul ε, hε]
        dsimp only [diff]
        rw [map_sub, hpb_nat (homOfLE hDV), hpb_nat (homOfLE hDU), hf k, htU,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact sub_self _
      have hloc := (hV_aff k).isLocalization_basicOpen (f k)
      let _ : Algebra Γ(B, V k) Γ(B, D) := (B.presheaf.map (homOfLE hDV).op).hom.toAlgebra
      obtain ⟨⟨c₀, ⟨_, m₀, rfl⟩⟩, hc₀⟩ := IsLocalization.surj (Submonoid.powers (f k)) ε
      -- `ε * (f k)^m₀ = c₀` in `Γ(B, D)`, so `j.app (V k) c₀` restricts to `0` on `A.basicOpen (j.app (V k) (f k))`.
      have hc₀_res : B.presheaf.map (homOfLE hDV).op c₀ =
          B.presheaf.map (homOfLE hDV).op (f k ^ m₀) * ε := by
        change algebraMap Γ(B, V k) Γ(B, D) c₀ = algebraMap Γ(B, V k) Γ(B, D) (f k ^ m₀) * ε
        rw [mul_comm, hc₀]
      have hA_aff : IsAffineOpen (j ⁻¹ᵁ V k) := (hV_aff k).preimage j
      have hA_zero : A.presheaf.map (homOfLE (j.preimage_mono hDV)).op (j.app (V k) c₀) = 0 := by
        have h1 : A.presheaf.map (homOfLE (j.preimage_mono hDV)).op (j.app (V k) c₀) =
            j.app D (B.presheaf.map (homOfLE hDV).op c₀) :=
          (ConcreteCategory.congr_hom (j.naturality (homOfLE hDV).op) c₀).symm
        rw [h1, hc₀_res, map_mul, hε_ker, mul_zero]
      -- Kill `j.app (V k) c₀` by a power of `j.app (V k) (f k)` on the affine open `j ⁻¹ᵁ V k`.
      have hA_loc := hA_aff.isLocalization_basicOpen (j.app (V k) (f k))
      let _ : Algebra Γ(A, j ⁻¹ᵁ V k) Γ(A, A.basicOpen (j.app (V k) (f k))) :=
        (A.presheaf.map (homOfLE (A.basicOpen_le (j.app (V k) (f k)))).op).hom.toAlgebra
      have hA_eq_pre : A.basicOpen (j.app (V k) (f k)) = j ⁻¹ᵁ D :=
        (Scheme.preimage_basicOpen j (f k)).symm
      have hA_zero' : algebraMap Γ(A, j ⁻¹ᵁ V k) Γ(A, A.basicOpen (j.app (V k) (f k)))
          (j.app (V k) c₀) = 0 := by
        have h1 : A.presheaf.map (homOfLE (A.basicOpen_le (j.app (V k) (f k)))).op (j.app (V k) c₀) =
            A.presheaf.map (eqToHom hA_eq_pre).op
              (A.presheaf.map (homOfLE (j.preimage_mono hDV)).op (j.app (V k) c₀)) := by
          symm
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
        change A.presheaf.map (homOfLE (A.basicOpen_le (j.app (V k) (f k)))).op (j.app (V k) c₀) = 0
        rw [h1, hA_zero, map_zero]
      obtain ⟨⟨_, m₁, rfl⟩, hm₁⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (j.app (V k) (f k)))
          Γ(A, A.basicOpen (j.app (V k) (f k))) _).mp hA_zero'
      refine ⟨m₁ + m₀, f k ^ m₁ * c₀, ?_, ?_⟩
      · rw [map_mul, map_pow]
        exact hm₁
      · rw [map_mul, hc₀_res, ← mul_assoc, ← map_mul, ← pow_add, mul_smul, hε]
    choose m₁_loc c₀ hc₀_ker hc₀_eq using hclear
    let N₁ : ℕ := Finset.univ.sup m₁_loc
    let c (k : ι) : Γ(B, V k) := f k ^ (N₁ - m₁_loc k) * c₀ k
    have hc_ker (k : ι) : j.app (V k) (c k) = 0 := by
      dsimp only [c]
      rw [map_mul, hc₀_ker k, mul_zero]
    have hc_eq (k : ι) :
        B.presheaf.map (homOfLE (B.basicOpen_le (f k))).op (c k) •
            LB.obj.presheaf.map (homOfLE (B.basicOpen_le (f k))).op (e k) =
          B.presheaf.map (homOfLE (B.basicOpen_le (f k))).op (f k ^ N₁) •
            (LB.obj.presheaf.map (homOfLE (B.basicOpen_le (f k))).op (f k • e k) -
              LB.obj.presheaf.map (homOfLE ((hDf k).le.trans inf_le_right)).op tU) := by
      dsimp only [c]
      rw [map_mul, mul_smul, hc₀_eq k, smul_smul, ← map_mul, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (f := m₁_loc) (Finset.mem_univ k))]
    -- Step 5: Transition functions `e k₁ = u (k₁, k₂) • e k₂` on `V k₁ ⊓ V k₂`.
    have hW_e (k₁ k₂ : ι) : V k₁ ⊓ V k₂ ≤ LB.obj.nonvanishingLocus
        (LB.obj.presheaf.map (homOfLE (inf_le_right : V k₁ ⊓ V k₂ ≤ V k₂)).op (e k₂)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl (inf_le_right.trans (hVe k₂))
    choose u hu using fun p : ι × ι ↦
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hW_e p.1 p.2)
        (LB.obj.presheaf.map (homOfLE (inf_le_left : V p.1 ⊓ V p.2 ≤ V p.1)).op (e p.1))
    beta_reduce at hu
    -- On `V k₁ ⊓ V k₂`, let `δ := f k₁ * u - f k₂`; then `j.app (V k₁ ⊓ V k₂) δ = 0`.
    have hδ_ker (p : ι × ι) :
        j.app (V p.1 ⊓ V p.2)
          (B.presheaf.map (homOfLE inf_le_left).op (f p.1) * u p -
            B.presheaf.map (homOfLE inf_le_right).op (f p.2)) = 0 := by
      apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hpb_nonvan _ (hW_e p.1 p.2))
      beta_reduce
      rw [zero_smul, ← hpb_smul, sub_smul, mul_smul, hu p,
        ← LB.obj.map_smul, ← LB.obj.map_smul, map_sub, hpb_nat (homOfLE inf_le_left),
        hpb_nat (homOfLE inf_le_right), hf p.1, hf p.2,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact sub_self _
    -- Step 6: On `V k₁ ⊓ V k₂`, the discrepancy `D p` restricts to `0` on `D(f k₂)`.
    let D_err (p : ι × ι) : Γ(B, V p.1 ⊓ V p.2) :=
      B.presheaf.map (homOfLE inf_le_right).op (f p.2) ^ N₁ *
        (B.presheaf.map (homOfLE inf_le_left).op (f p.1) * u p -
          B.presheaf.map (homOfLE inf_le_right).op (f p.2)) -
      (u p ^ (N₁ + 1) * B.presheaf.map (homOfLE inf_le_left).op (c p.1) -
        B.presheaf.map (homOfLE inf_le_right).op (c p.2))
    have hD_kill (p : ι × ι) : ∃ m : ℕ,
        B.presheaf.map (homOfLE inf_le_right).op (f p.2) ^ m * D_err p = 0 := by
      let W12 : B.Opens := V p.1 ⊓ V p.2
      let fk2 : Γ(B, W12) := B.presheaf.map (homOfLE (inf_le_right : W12 ≤ V p.2)).op (f p.2)
      have hW12_cpt : IsCompact (W12 : Set B) := TopologicalSpace.NoetherianSpace.isCompact _
      -- Use `exists_pow_smul_eq_zero_of_isCompact` on the structure sheaf `unit B`!
      let unitB : B.Modules := SheafOfModules.unit B.ringCatSheaf
      let d_err : Γ(unitB, W12) := D_err p
      have hres_zero : unitB.basicOpenRestrict fk2 d_err = 0 := by
        rw [Scheme.Modules.basicOpenRestrict_apply]
        change B.presheaf.map (homOfLE (B.basicOpen_le fk2)).op (D_err p) = 0
        let O : B.Opens := B.basicOpen fk2
        have hO_eq : O = V p.1 ⊓ V p.2 ⊓ U := by
          dsimp only [O, fk2]
          rw [Scheme.basicOpen_res, hDf p.2]
          ext y
          show y ∈ V p.1 ⊓ V p.2 ⊓ (V p.2 ⊓ U) ↔ y ∈ V p.1 ⊓ V p.2 ⊓ U
          simp only [TopologicalSpace.Opens.mem_inf]
          tauto
        have hO1 : O ≤ B.basicOpen (f p.1) := by
          rw [hO_eq, hDf p.1]
          exact fun y hy ↦ ⟨hy.1.1, hy.2⟩
        have hO2 : O ≤ B.basicOpen (f p.2) := by
          rw [hO_eq, hDf p.2]
          exact fun y hy ↦ ⟨hy.1.2, hy.2⟩
        have hOe2 : O ≤ LB.obj.nonvanishingLocus
            (LB.obj.presheaf.map (homOfLE (hO2.trans (B.basicOpen_le (f p.2)))).op (e p.2)) := by
          rw [Scheme.Modules.nonvanishingLocus_map]
          exact le_inf le_rfl (hO2.trans ((B.basicOpen_le (f p.2)).trans (hVe p.2)))
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus hOe2
        beta_reduce
        rw [zero_smul]
        change B.presheaf.map (homOfLE (B.basicOpen_le fk2)).op (D_err p) •
            LB.obj.presheaf.map (homOfLE (hO2.trans (B.basicOpen_le (f p.2)))).op (e p.2) = 0
        -- Pull back `hc_eq p.1`, `hc_eq p.2`, and `hu p` to `O`.
        let r_OW : Γ(B, W12) →+* Γ(B, O) := (B.presheaf.map (homOfLE (B.basicOpen_le fk2)).op).hom
        let f1O : Γ(B, O) := B.presheaf.map (homOfLE (hO1.trans (B.basicOpen_le (f p.1)))).op (f p.1)
        let f2O : Γ(B, O) := B.presheaf.map (homOfLE (hO2.trans (B.basicOpen_le (f p.2)))).op (f p.2)
        let uO : Γ(B, O) := r_OW (u p)
        let c1O : Γ(B, O) := B.presheaf.map (homOfLE (hO1.trans (B.basicOpen_le (f p.1)))).op (c p.1)
        let c2O : Γ(B, O) := B.presheaf.map (homOfLE (hO2.trans (B.basicOpen_le (f p.2)))).op (c p.2)
        let e1O : Γ(LB.obj, O) :=
          LB.obj.presheaf.map (homOfLE (hO1.trans (B.basicOpen_le (f p.1)))).op (e p.1)
        let e2O : Γ(LB.obj, O) :=
          LB.obj.presheaf.map (homOfLE (hO2.trans (B.basicOpen_le (f p.2)))).op (e p.2)
        let tUO : Γ(LB.obj, O) :=
          LB.obj.presheaf.map (homOfLE (hO2.trans ((hDf p.2).le.trans inf_le_right))).op tU
        have huO : uO • e2O = e1O := by
          have h := congrArg (LB.obj.presheaf.map (homOfLE (B.basicOpen_le fk2)).op) (hu p)
          rw [LB.obj.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
          exact h
        have hc1O : c1O • e1O = f1O ^ N₁ • (f1O • e1O - tUO) := by
          have h := congrArg (LB.obj.presheaf.map (homOfLE hO1).op) (hc_eq p.1)
          simp only [LB.obj.map_smul, map_sub, map_pow, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp] at h
          exact h
        have hc2O : c2O • e2O = f2O ^ N₁ • (f2O • e2O - tUO) := by
          have h := congrArg (LB.obj.presheaf.map (homOfLE hO2).op) (hc_eq p.2)
          simp only [LB.obj.map_smul, map_sub, map_pow, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp] at h
          exact h
        -- Express `tUO` via `e2O` so we can use `hring_kill`!
        obtain ⟨α, hα⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hOe2
          (f2O • e2O - tUO)
        beta_reduce at hα
        have hα_ker : j.app O α = 0 := by
          apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hpb_nonvan _ hOe2)
          beta_reduce
          rw [zero_smul, ← hpb_smul α, hα, map_sub]
          dsimp only [f2O, e2O, tUO]
          rw [← LB.obj.map_smul (homOfLE (hO2.trans (B.basicOpen_le (f p.2)))),
            hpb_nat (homOfLE (hO2.trans (B.basicOpen_le (f p.2)))),
            hpb_nat (homOfLE (hO2.trans ((hDf p.2).le.trans inf_le_right))),
            hf p.2, htU, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← ConcreteCategory.comp_apply, ← Functor.map_comp]
          exact sub_self _
        have hδO_ker : j.app O (f1O * uO - f2O) = 0 := by
          have hnat := ConcreteCategory.congr_hom (j.naturality (homOfLE (B.basicOpen_le fk2)).op)
            (B.presheaf.map (homOfLE inf_le_left).op (f p.1) * u p -
              B.presheaf.map (homOfLE inf_le_right).op (f p.2))
          have h := congrArg (A.presheaf.map (homOfLE (j.preimage_mono (B.basicOpen_le fk2))).op)
            (hδ_ker p)
          rw [map_zero] at h
          have hr : f1O * uO - f2O = B.presheaf.map (homOfLE (B.basicOpen_le fk2)).op
              (B.presheaf.map (homOfLE inf_le_left).op (f p.1) * u p -
                B.presheaf.map (homOfLE inf_le_right).op (f p.2)) := by
            simp only [map_sub, map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
            rfl
          rw [hr, ← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply]
          exact h
        have hc1_eval : (uO ^ (N₁ + 1) * c1O) • e2O =
            (f1O * uO) ^ N₁ • ((f1O * uO - f2O) • e2O + α • e2O) := by
          have h1 : (uO ^ (N₁ + 1) * c1O) • e2O = (uO ^ N₁ * c1O) • e1O := by
            rw [pow_succ, mul_assoc, mul_comm uO c1O, ← mul_assoc, mul_smul, huO]
          rw [h1, mul_smul, hc1O, ← mul_smul, ← mul_pow, mul_comm uO f1O, ← huO, ← mul_smul]
          congr 1
          rw [hα, sub_smul]
          abel
        have hkill1 : (f1O * uO) ^ N₁ * (f1O * uO - f2O) = f2O ^ N₁ * (f1O * uO - f2O) := by
          simpa [add_sub_cancel] using
            hring_kill f2O (f1O * uO - f2O) (f1O * uO - f2O) (hker_mul hδO_ker hδO_ker) N₁
        have hkill2 : (f1O * uO) ^ N₁ * α = f2O ^ N₁ * α := by
          simpa [add_sub_cancel] using
            hring_kill f2O (f1O * uO - f2O) α (hker_mul hδO_ker hα_ker) N₁
        have hc1_eval' : (uO ^ (N₁ + 1) * c1O) • e2O =
            (f2O ^ N₁ * (f1O * uO - f2O) + f2O ^ N₁ * α) • e2O := by
          rw [hc1_eval, smul_add, smul_smul, smul_smul, hkill1, hkill2, add_smul]
        have hc2_eval' : c2O • e2O = (f2O ^ N₁ * α) • e2O := by
          rw [hc2O, ← hα, smul_smul]
        have hD_eval : B.presheaf.map (homOfLE (B.basicOpen_le fk2)).op (D_err p) =
            f2O ^ N₁ * (f1O * uO - f2O) - (uO ^ (N₁ + 1) * c1O - c2O) := by
          simp only [D_err, map_sub, map_mul, map_pow, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp]
          rfl
        rw [hD_eval, sub_smul, sub_smul, hc1_eval', hc2_eval', add_smul]
        abel
      obtain ⟨m, hm⟩ := unitB.exists_pow_smul_eq_zero_of_isCompact
        hW12_cpt fk2 d_err hres_zero
      exact ⟨m, hm⟩
    choose m₂_loc hm₂ using hD_kill
    let N₂ : ℕ := Finset.univ.sup m₂_loc
    have hD_zero (p : ι × ι) :
        B.presheaf.map (homOfLE inf_le_right).op (f p.2) ^ N₂ * D_err p = 0 := by
      have hle : m₂_loc p ≤ N₂ := Finset.le_sup (f := m₂_loc) (Finset.mem_univ p)
      have hsub : N₂ = (N₂ - m₂_loc p) + m₂_loc p := (Nat.sub_add_cancel hle).symm
      rw [hsub, pow_add, mul_assoc, hm₂ p, mul_zero]
    -- Step 7: Glue `g_k • tensorPowSection (e k) n` on `{V k}` to a global section `t`.
    let n : ℕ := N₁ + N₂ + 1
    let g (k : ι) : Γ(B, V k) := f k ^ n - (n : Γ(B, V k)) * f k ^ N₂ * c k
    let z (k : ι) : Γ(TauCeti.tensorPow LB.obj n, V k) :=
      g k • Scheme.Modules.tensorPowSection (e k) n
    have hz_compat : TopCat.Presheaf.IsCompatible (TauCeti.tensorPow LB.obj n).presheaf V z := by
      intro k₁ k₂
      change (TauCeti.tensorPow LB.obj n).presheaf.map (homOfLE inf_le_left).op (z k₁) =
        (TauCeti.tensorPow LB.obj n).presheaf.map (homOfLE inf_le_right).op (z k₂)
      simp only [z, Scheme.Modules.map_smul, Scheme.Modules.map_tensorPowSection]
      rw [← hu (k₁, k₂), Scheme.Modules.tensorPowSection_smul, smul_smul]
      congr 1
      -- Pure ring algebra in `Γ(B, V k₁ ⊓ V k₂)`!
      let f1 : Γ(B, V k₁ ⊓ V k₂) := B.presheaf.map (homOfLE inf_le_left).op (f k₁)
      let f2 : Γ(B, V k₁ ⊓ V k₂) := B.presheaf.map (homOfLE inf_le_right).op (f k₂)
      let u12 : Γ(B, V k₁ ⊓ V k₂) := u (k₁, k₂)
      let c1 : Γ(B, V k₁ ⊓ V k₂) := B.presheaf.map (homOfLE inf_le_left).op (c k₁)
      let c2 : Γ(B, V k₁ ⊓ V k₂) := B.presheaf.map (homOfLE inf_le_right).op (c k₂)
      let δ : Γ(B, V k₁ ⊓ V k₂) := f1 * u12 - f2
      have hδ0 : j.app (V k₁ ⊓ V k₂) δ = 0 := hδ_ker (k₁, k₂)
      have hc1_0 : j.app (V k₁ ⊓ V k₂) c1 = 0 := by
        have hnat := ConcreteCategory.congr_hom
          (j.naturality (homOfLE (inf_le_left : V k₁ ⊓ V k₂ ≤ V k₁)).op) (c k₁)
        change j.app (V k₁ ⊓ V k₂)
          (B.presheaf.map (homOfLE (inf_le_left : V k₁ ⊓ V k₂ ≤ V k₁)).op (c k₁)) = 0
        rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply, hc_ker k₁, map_zero]
      have hf1u : f1 * u12 = f2 + δ := by simp [δ]
      have hpow1 : (f1 * u12) ^ n = f2 ^ n + (n : Γ(B, V k₁ ⊓ V k₂)) * f2 ^ (N₁ + N₂) * δ := by
        rw [hf1u]
        exact hring_binom f2 δ (hker_mul hδ0 hδ0) (N₁ + N₂)
      have hpow2 : (f1 * u12) ^ N₂ * c1 = f2 ^ N₂ * c1 := by
        rw [hf1u]
        exact hring_kill f2 δ c1 (hker_mul hδ0 hc1_0) N₂
      have hD : f2 ^ N₂ * (f2 ^ N₁ * δ - (u12 ^ (N₁ + 1) * c1 - c2)) = 0 := hD_zero (k₁, k₂)
      dsimp only [g]
      simp only [map_sub, map_mul, map_pow, map_natCast]
      change (f1 ^ n - (n : Γ(B, V k₁ ⊓ V k₂)) * f1 ^ N₂ * c1) * u12 ^ n =
        f2 ^ n - (n : Γ(B, V k₁ ⊓ V k₂)) * f2 ^ N₂ * c2
      have h1 : (f1 ^ n - (n : Γ(B, V k₁ ⊓ V k₂)) * f1 ^ N₂ * c1) * u12 ^ n =
          (f1 * u12) ^ n - (n : Γ(B, V k₁ ⊓ V k₂)) * ((f1 * u12) ^ N₂ * c1) * u12 ^ (N₁ + 1) := by
        have hun : u12 ^ n = u12 ^ N₂ * u12 ^ (N₁ + 1) := by
          dsimp only [n]
          rw [← pow_add]
          congr 1
          omega
        rw [sub_mul, ← mul_pow, hun]
        ring
      rw [h1, hpow1, hpow2]
      have h2 : f2 ^ n + ↑n * f2 ^ (N₁ + N₂) * δ - ↑n * (f2 ^ N₂ * c1) * u12 ^ (N₁ + 1) -
          (f2 ^ n - ↑n * f2 ^ N₂ * c2) =
          ↑n * (f2 ^ N₂ * (f2 ^ N₁ * δ - (u12 ^ (N₁ + 1) * c1 - c2))) := by
        rw [pow_add f2 N₁ N₂]
        ring
      exact sub_eq_zero.mp (h2.trans (by rw [hD, mul_zero]))
    obtain ⟨t₀, ht₀, -⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨(TauCeti.tensorPow LB.obj n).presheaf, (TauCeti.tensorPow LB.obj n).isSheaf⟩ :
        TopCat.Sheaf AddCommGrpCat B) V ⊤ (fun k ↦ (V k).leTop) hV_cov z hz_compat
    -- Step 8: Show `TauCeti.tensorPow LB.obj n ≅ (TauCeti.tensorPow LB n).obj` and transfer `t₀`.
    have hpow_iso : ∀ m : ℕ, Nonempty (TauCeti.tensorPow LB.obj m ≅ (TauCeti.tensorPow LB m).obj) := by
      intro m
      exact ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj LB m).symm⟩
    obtain ⟨eK⟩ := hpow_iso n
    let K : TauCeti.AlgebraicGeometry.InvertibleSheaf B := TauCeti.tensorPow LB n
    let t : Γ(K.obj, ⊤) := eK.hom.app ⊤ t₀
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B (TauCeti.tensorPow LB.obj n) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B).prop_of_iso eK.symm K.property
    have ht_loc : K.obj.nonvanishingLocus t = U := by
      rw [@Scheme.Modules.nonvanishingLocus_hom_app _ _ this _ _ eK _ t₀]
      ext y
      obtain ⟨k, hyk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hV_cov (TopologicalSpace.Opens.mem_top y))
      have hloc_k : V k ⊓ @Scheme.Modules.nonvanishingLocus _ _ this _ t₀ = B.basicOpen (g k) := by
        have he_pow : V k ≤ @Scheme.Modules.nonvanishingLocus _ _ this _
            (Scheme.Modules.tensorPowSection (e k) n) := by
          rw [@Scheme.Modules.le_nonvanishingLocus_iff _ _ this _ _ _ (𝟙 (V k))]
          intro W' l
          simpa only [Category.comp_id] using
            Scheme.Modules.bijective_smul_tensorPowSection (e k)
              ((Scheme.Modules.le_nonvanishingLocus_iff (e k) (𝟙 (V k))).mp (by
                simpa using hVe k)) n W' l
        exact (@Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus _ _ this _ _ (V k).leTop t₀ _ he_pow _
          (ht₀ k).symm).symm
      have hbasic_g : B.basicOpen (g k) = B.basicOpen (f k) := by
        have hnil : ((n : Γ(B, V k)) * f k ^ N₂ * c k) * ((n : Γ(B, V k)) * f k ^ N₂ * c k) = 0 := by
          have hc2 : c k * c k = 0 := hker_mul (hc_ker k) (hc_ker k)
          calc ((n : Γ(B, V k)) * f k ^ N₂ * c k) * ((n : Γ(B, V k)) * f k ^ N₂ * c k)
              = ((n : Γ(B, V k)) * f k ^ N₂) ^ 2 * (c k * c k) := by ring
            _ = 0 := by rw [hc2, mul_zero]
        have hunit_add : ∀ {R : Type u} [CommRing R] {u b : R},
            IsUnit u → b * b = 0 → IsUnit (u + b) := by
          rintro R _ u b ⟨v, rfl⟩ hb
          refine isUnit_iff_exists_inv.mpr ⟨v.inv * (1 - v.inv * b), ?_⟩
          calc (v.val + b) * (v.inv * (1 - v.inv * b))
              = (v.val * v.inv) - (v.val * v.inv) * (v.inv * b) + b * v.inv -
                  v.inv * v.inv * (b * b) := by ring
            _ = 1 := by rw [v.val_inv, hb]; ring
        have hbasic_nil : B.basicOpen (g k) = B.basicOpen (f k ^ n) := by
          ext p
          by_cases hp : p ∈ V k
          · change p ∈ B.basicOpen (g k) ↔ p ∈ B.basicOpen (f k ^ n)
            rw [B.mem_basicOpen _ _ hp, B.mem_basicOpen _ _ hp]
            let a_p := B.presheaf.germ (V k) p hp (f k ^ n)
            let b_p := B.presheaf.germ (V k) p hp ((n : Γ(B, V k)) * f k ^ N₂ * c k)
            have hb2 : b_p * b_p = 0 := by
              rw [← map_mul, hnil, map_zero]
            change IsUnit (B.presheaf.germ (V k) p hp (f k ^ n - (n : Γ(B, V k)) * f k ^ N₂ * c k)) ↔
              IsUnit a_p
            rw [map_sub]
            change IsUnit (a_p - b_p) ↔ IsUnit a_p
            constructor
            · intro hu
              have : a_p = (a_p - b_p) + b_p := by ring
              rw [this]
              exact hunit_add hu hb2
            · intro hu
              have : a_p - b_p = a_p + (-b_p) := by ring
              rw [this]
              exact hunit_add hu (by simpa [neg_mul, mul_neg, neg_neg] using hb2)
          · constructor
            · intro h; exact absurd (B.basicOpen_le _ h) hp
            · intro h; exact absurd (B.basicOpen_le _ h) hp
        rw [hbasic_nil, Scheme.basicOpen_pow _ _ (by omega)]
      have hmem : y ∈ V k ⊓ @Scheme.Modules.nonvanishingLocus _ _ this _ t₀ ↔ y ∈ V k ⊓ U := by
        rw [hloc_k, hbasic_g, hDf k]
      exact ⟨fun hy ↦ (hmem.mp ⟨hyk, hy⟩).2, fun hy ↦ (hmem.mpr ⟨hyk, hy⟩).2⟩
    refine ⟨n, K, t, by omega, ?_, ht_loc⟩
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow LB n
  have hsq_transfer :
      ∀ {A B : Scheme.{u}} (j : A ⟶ B) [IsClosedImmersion j]
        [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B],
        j.ker ^ 2 = ⊥ →
        ∀ (LB : TauCeti.AlgebraicGeometry.InvertibleSheaf B)
          (LA : TauCeti.AlgebraicGeometry.InvertibleSheaf A),
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk LB) =
            TauCeti.AlgebraicGeometry.LineBundleClass.mk LA →
          HodgeAtoms.HasAffineSectionBasis A LA →
          HodgeAtoms.HasAffineSectionBasis B LB := by
    intro A B j _ _ _ hj2 LB LA hcls hA W x hx
    have hj_surj : Function.Surjective j.base := by
      intro y
      have hsup : j.ker.support = ⊤ := by
        have h1 : (j.ker ^ 2).support = j.ker.support :=
          Scheme.IdealSheafData.support_pow (I := j.ker) 2 (by norm_num)
        rw [← h1, hj2, Scheme.IdealSheafData.support_bot]
      have hrange : Set.range j.base = (j.ker.support : Set B) := by
        have hcl : closure (Set.range j.base) = Set.range j.base :=
          j.isClosedEmbedding.isClosed_range.closure_eq
        rw [← hcl]
        exact (Scheme.Hom.support_ker j).symm
      rw [← Set.mem_range, hrange, hsup]
      trivial
    have hj_inj : Function.Injective j.base := j.isClosedEmbedding.injective
    have hj_open : ∀ s : Set A, IsOpen s → IsOpen (j.base '' s) := by
      intro s hs
      have hcompl : (j.base '' s)ᶜ = j.base '' sᶜ :=
        (Set.image_compl_eq ⟨hj_inj, hj_surj⟩).symm
      rw [← isClosed_compl_iff, hcompl]
      exact j.isClosedEmbedding.isClosedMap _ hs.isClosed_compl
    obtain ⟨xA, hxA_eq⟩ := hj_surj x
    have hxAW : xA ∈ j ⁻¹ᵁ W := by
      show j.base xA ∈ W
      rwa [hxA_eq]
    obtain ⟨d, KA, sA, UA, hd, hKA, hUA_aff, hxUA, hUA_W, hUA_triv⟩ := hA (j ⁻¹ᵁ W) xA hxAW
    have hUA_loc : UA = KA.obj.nonvanishingLocus sA := (hnonvanishing KA sA UA).mp hUA_triv
    obtain ⟨LBd, hLBd⟩ : ∃ LBd : TauCeti.AlgebraicGeometry.InvertibleSheaf B,
        LBd = TauCeti.tensorPow LB d := ⟨_, rfl⟩
    have hLBd_pull : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj LBd) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk KA := by
      rw [hLBd, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow, hcls, hKA]
    obtain ⟨φ⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hLBd_pull.symm
    let s' : Γ(((Scheme.Modules.pullback j).obj LBd.obj), ⊤) := φ.hom.app ⊤ sA
    have hs'_loc : ((Scheme.Modules.pullback j).obj LBd.obj).nonvanishingLocus s' = UA :=
      (Scheme.Modules.nonvanishingLocus_hom_app φ sA).trans hUA_loc.symm
    let U : B.Opens := ⟨j.base '' (UA : Set A), hj_open _ UA.isOpen⟩
    have hjU : j ⁻¹ᵁ U = UA := by
      ext a
      constructor
      · rintro ⟨a', ha', ha'a⟩
        rwa [← hj_inj ha'a]
      · intro ha
        exact ⟨a, ha, rfl⟩
    have hxU : x ∈ U := ⟨xA, hxUA, hxA_eq⟩
    have hUW : U ≤ W := by
      rintro y ⟨a, ha, rfl⟩
      exact hUA_W ha
    let jU : UA.toScheme ⟶ U.toScheme := j.resLE U UA hjU.symm.le
    have hjU_pb : IsPullback jU UA.ι U.ι j := j.isPullback_resLE_of_eq U hjU.symm
    have : IsClosedImmersion jU :=
      MorphismProperty.of_isPullback hjU_pb.flip inferInstance
    have : AlgebraicGeometry.IsNoetherian U.toScheme :=
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp
          (TopologicalSpace.NoetherianSpace.isCompact (U : Set B)) }
    have : AlgebraicGeometry.IsNoetherian UA.toScheme :=
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp
          (TopologicalSpace.NoetherianSpace.isCompact (UA : Set A)) }
    have hjU_ker2 : jU.ker ^ 2 = ⊥ := by
      have hker : jU.ker = j.ker.comap U.ι :=
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback j hjU_pb
      rw [hker, ← Scheme.IdealSheafData.comap_pow, hj2, Scheme.IdealSheafData.comap_bot]
    have hU_aff : IsAffineOpen U := hsq_affine jU hjU_ker2 hUA_aff
    obtain ⟨m, K, t, hm, hK_mk, hK_loc⟩ :=
      hsq_lift j hj2 LBd s' U hU_aff (hjU.trans hs'_loc.symm)
    refine ⟨d * m, K, t, U, Nat.mul_pos hd hm, ?_, hU_aff, hxU, hUW,
      (hnonvanishing K t U).mpr hK_loc.symm⟩
    rw [hK_mk, hLBd, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow, pow_mul]
  obtain ⟨N, hNpos, hNker⟩ :=
    HodgeAtoms.homeomorphic_closed_immersion_kernel_is_nilpotent i hhomeo
  have hnil :
      ∀ (n : ℕ), 0 < n →
        ∀ {A B : Scheme.{u}} (j : A ⟶ B) [IsClosedImmersion j]
          [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B],
          j.ker ^ n = ⊥ →
          ∀ (LB : TauCeti.AlgebraicGeometry.InvertibleSheaf B)
            (LA : TauCeti.AlgebraicGeometry.InvertibleSheaf A),
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk LB) =
              TauCeti.AlgebraicGeometry.LineBundleClass.mk LA →
            HodgeAtoms.HasAffineSectionBasis A LA →
            HodgeAtoms.HasAffineSectionBasis B LB := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
    | succ n ih =>
      intro _ A B j _ _ _ hker LB LA hcls hA
      cases n with
      | zero =>
        rw [pow_one] at hker
        have : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
        exact hiso_transfer j LB LA hcls hA
      | succ m =>
        let J : B.IdealSheafData := j.ker ^ (m + 1)
        let Y : Scheme.{u} := J.subscheme
        let j₂ : Y ⟶ B := J.subschemeι
        have hJle : J ≤ j.ker := by
          have : j.ker ^ (m + 1) = j.ker ^ m * j.ker := pow_succ j.ker m
          rw [show J = j.ker ^ (m + 1) from rfl, this]
          exact mul_le_of_le_one_left bot_le le_top
        have hlift_le : j₂.ker ≤ j.ker := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact hJle
        let j₁ : A ⟶ Y := IsClosedImmersion.lift j₂ j hlift_le
        have hj12 : j₁ ≫ j₂ = j := IsClosedImmersion.lift_fac j₂ j hlift_le
        have : IsClosedImmersion j₁ := by
          have : IsClosedImmersion (j₁ ≫ j₂) := hj12.symm ▸ inferInstance
          exact IsClosedImmersion.of_comp_isClosedImmersion j₁ j₂
        have : AlgebraicGeometry.IsNoetherian Y :=
          { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian j₂
            toCompactSpace := @QuasiCompact.compactSpace_of_compactSpace _ _ j₂ inferInstance
              ‹AlgebraicGeometry.IsNoetherian B›.toCompactSpace }
        have hj2_ker2 : j₂.ker ^ 2 = ⊥ := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          have hpow : J ^ 2 = j.ker ^ (m + 2) * j.ker ^ m := by
            dsimp only [J]
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          rw [hpow, hker]
          exact le_bot_iff.mp (mul_le_of_le_one_right bot_le le_top)
        have hj1_ker : j₁.ker ^ (m + 1) = ⊥ := by
          have h1 : j₁.ker = j.ker.comap j₂ := by
            rw [← hj12, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
          rw [h1, ← Scheme.IdealSheafData.comap_pow]
          change J.comap j₂ = ⊥
          rw [← Scheme.IdealSheafData.ker_subschemeι (I := J)]
          exact Scheme.Hom.comap_ker_self j₂
        let LY : TauCeti.AlgebraicGeometry.InvertibleSheaf Y :=
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j₂).obj LB
        have hcls₁ : TauCeti.AlgebraicGeometry.LineBundleClass.pullback j₁
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk LY) =
            TauCeti.AlgebraicGeometry.LineBundleClass.mk LA := by
          rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hj12, hcls]
        have hY : HodgeAtoms.HasAffineSectionBasis Y LY :=
          ih (Nat.succ_pos m) j₁ hj1_ker LY LA hcls₁ hA
        exact hsq_transfer j₂ hj2_ker2 LB LY
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk j₂ LB) hY
  exact hnil N hNpos i hNker L M hclass hM

end
