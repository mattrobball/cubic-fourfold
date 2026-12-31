module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

public section

namespace HodgeAtoms

universe u

private theorem affine_exactness_gluing_epi
    {X : Scheme.{u}} {J : Type u} (U : J → X.Opens)
    {F₁ F₂ F₃ : X.Modules} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃)
    (hcomp : f ≫ g = 0)
    (choose : ∀ x : X, ∃ j, x ∈ U j)
    (restricted_case : ∀ j, ((ShortComplex.mk f g hcomp).map
      (AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι)).ShortExact) :
    Epi ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map g) := by
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp ?_
  refine (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).2 ?_
  intro x
  obtain ⟨j, hxj⟩ := choose x
  have hepiU := (TauCeti.SheafOfModules.shortExact_map_toSheaf (restricted_case j)).epi_g
  have hlocU := (TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr hepiU
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hlocU ⟨x, hxj⟩
  have hmid : Epi ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι ⋙
        AlgebraicGeometry.Scheme.Modules.toPresheaf ((U j : X.Opens) : Scheme.{u}) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ⟨x, hxj⟩).map g) :=
    (AddCommGrpCat.epi_iff_surjective _).2 hsurj
  have hnat := (AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).hom.naturality g
  have step1 : ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₂).hom ≫
      ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g) =
    ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι ⋙
        AlgebraicGeometry.Scheme.Modules.toPresheaf ((U j : X.Opens) : Scheme.{u}) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ⟨x, hxj⟩).map g) ≫
      ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₃).hom :=
    hnat.symm
  have he3 : Epi ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₃).hom := by
    infer_instance
  have hcomp : Epi (((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₂).hom ≫
      ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g)) := by
    rw [step1]
    exact epi_comp' hmid he3
  have he' : Epi ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g) :=
    epi_of_epi ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₂).hom _
  exact (AddCommGrpCat.epi_iff_surjective _).1 he'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Let `X` be a scheme, let `U j` be an affine open cover of `X`, and let
`F₁ ⟶ F₂ ⟶ F₃` be a composable sequence of quasi-coherent `𝒪_X`-modules.
If the sequence of modules of sections over every member of the cover is short
exact, then the sequence of sheaves is short exact. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.affine_exactness_gluing"]
theorem affine_exactness_gluing
    {X : Scheme.{u}} {J : Type u} (U : J → X.Opens)
    (hcover : ⨆ j, U j = ⊤)
    (haffine : ∀ j, IsAffineOpen (U j))
    (F₁ F₂ F₃ : X.Modules)
    [F₁.IsQuasicoherent] [F₂.IsQuasicoherent] [F₃.IsQuasicoherent]
    (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃)
    (hsections : ∀ j,
      Function.Injective (f.app (U j)) ∧
      Function.Exact (f.app (U j)) (g.app (U j)) ∧
      Function.Surjective (g.app (U j))) :
    ∃ hcomp : f ≫ g = 0, (ShortComplex.mk f g hcomp).ShortExact := by
  -- On an affine scheme, a map out of a quasi-coherent module is determined
  -- by global sections, via the existing isomorphism from its associated module.
  have affine_zero : ∀ (Y : Scheme.{u}) [IsAffine Y] (M N : Y.Modules)
      [M.IsQuasicoherent] (φ : M ⟶ N), φ.app (⊤ : Y.Opens) = 0 → φ = 0 := by
    intro Y hiY M N hq φ hΓ
    let R : CommRingCat.{u} := Γ(Y, (⊤ : Y.Opens))
    let e : Y ≅ AlgebraicGeometry.Spec R := Y.isoSpec
    let T := AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv
    let φ' := T.map φ
    have htop : e.inv ''ᵁ (⊤ : (AlgebraicGeometry.Spec R).Opens) = (⊤ : Y.Opens) := by
      rw [AlgebraicGeometry.Scheme.Hom.image_top_eq_opensRange]
      exact AlgebraicGeometry.Scheme.Hom.opensRange_of_isIso _
    have hΓ' : φ'.app (⊤ : (AlgebraicGeometry.Spec R).Opens) = 0 := by
      change φ.app (e.inv ''ᵁ (⊤ : (AlgebraicGeometry.Spec R).Opens)) = 0
      rw [htop]
      exact hΓ
    have hmap : AlgebraicGeometry.moduleSpecΓFunctor.map φ' = 0 := by
      ext s
      exact congrArg (fun k => k s) hΓ'
    have hq' : (T.obj M).IsQuasicoherent := by
      dsimp [T]
      infer_instance
    have hnat := AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans.naturality φ'
    have hφ' : φ' = 0 := by
      apply (cancel_epi (T.obj M).fromTildeΓ).mp
      have hnat' := hnat.symm
      simp only [AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans,
        Functor.comp_map, Functor.id_map] at hnat'
      rw [hmap, Functor.map_zero, Limits.zero_comp] at hnat'
      simpa only [Limits.comp_zero] using hnat'
    have α : T ⋙ AlgebraicGeometry.Scheme.Modules.restrictFunctor e.hom ≅ 𝟭 Y.Modules :=
      (AlgebraicGeometry.Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
        AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr
          (show e.hom ≫ e.inv = 𝟙 Y from e.hom_inv_id) ≪≫
        AlgebraicGeometry.Scheme.Modules.restrictFunctorId
    have hfaith : T.Faithful := CategoryTheory.Functor.Faithful.of_comp_iso α
    apply T.map_injective
    simpa only [Functor.map_zero] using hφ'
  have hlocal : ∀ j, (AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι).map
      (f ≫ g) = 0 := by
    intro j
    have hI : IsAffine ((U j : X.Opens) : Scheme.{u}) := haffine j
    apply affine_zero ((U j : X.Opens) : Scheme.{u}) _ _
    change (f ≫ g).app ((U j).ι ''ᵁ (⊤ : ((U j : X.Opens) : Scheme.{u}).Opens)) = 0
    rw [AlgebraicGeometry.Scheme.Opens.ι_image_top]
    ext s
    exact (hsections j).2.1.apply_apply_eq_zero s
  -- The intersections with the cover cover every open V. Sheaf separatedness
  -- then detects equality of the composite and zero on arbitrary sections.
  have hcomp : f ≫ g = 0 := by
    apply AlgebraicGeometry.Scheme.Modules.hom_ext
    intro V
    ext s
    apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, F₃.isSheaf⟩ (fun j => U j ⊓ V) V
      (fun _ => homOfLE inf_le_right) (by rw [← iSup_inf_eq, hcover, top_inf_eq])
    intro j
    have hz := congrArg
      (fun k => k.app ((U j).ι ⁻¹ᵁ V)) (hlocal j)
    change (f ≫ g).app ((U j).ι ''ᵁ ((U j).ι ⁻¹ᵁ V)) = 0 at hz
    rw [AlgebraicGeometry.Scheme.Hom.image_preimage_eq_opensRange_inf,
      AlgebraicGeometry.Scheme.Opens.opensRange_ι] at hz
    change F₃.presheaf.map (homOfLE inf_le_right).op ((f ≫ g).app V s) =
      F₃.presheaf.map (homOfLE inf_le_right).op (0 : Γ(F₃, V))
    change F₃.presheaf.map (homOfLE (show U j ⊓ V ≤ V from inf_le_right)).op
      ((f ≫ g).mapPresheaf.app (.op V) s) = _
    rw [← NatTrans.naturality_apply (f ≫ g).mapPresheaf]
    change (f ≫ g).app (U j ⊓ V) _ = _
    rw [hz]
    simp
  refine ⟨hcomp, ?_⟩
  -- The affine case: on an affine scheme, short exactness of a complex of
  -- quasi-coherent modules follows from short exactness of global sections.
  have affine_case : ∀ (Y : Scheme.{u}) [IsAffine Y] (M₁ M₂ M₃ : Y.Modules)
      [M₁.IsQuasicoherent] [M₂.IsQuasicoherent] [M₃.IsQuasicoherent]
      (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (hab : a ≫ b = 0)
      (hΓ : Function.Injective (a.app (⊤ : Y.Opens)) ∧
        Function.Exact (a.app (⊤ : Y.Opens)) (b.app (⊤ : Y.Opens)) ∧
        Function.Surjective (b.app (⊤ : Y.Opens))),
      (ShortComplex.mk a b hab).ShortExact := by
    intro Y hiY M₁ M₂ M₃ hq₁ hq₂ hq₃ a b hab hΓ
    have hY : IsAffine Y := hiY
    have hq₁' : M₁.IsQuasicoherent := hq₁
    have hq₂' : M₂.IsQuasicoherent := hq₂
    have hq₃' : M₃.IsQuasicoherent := hq₃
    let R : CommRingCat.{u} := Γ(Y, (⊤ : Y.Opens))
    let e : Y ≅ AlgebraicGeometry.Spec R := Y.isoSpec
    have hΓF : (AlgebraicGeometry.moduleSpecΓFunctor (R := R)).PreservesZeroMorphisms :=
      ⟨fun _ _ => rfl⟩
    let S₁ : ShortComplex (AlgebraicGeometry.Spec R).Modules :=
      (ShortComplex.mk a b hab).map (AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv)
    let S₂ : ShortComplex (ModuleCat R) := S₁.map AlgebraicGeometry.moduleSpecΓFunctor
    have htop : e.inv ''ᵁ (⊤ : (AlgebraicGeometry.Spec R).Opens) = (⊤ : Y.Opens) := by
      rw [AlgebraicGeometry.Scheme.Hom.image_top_eq_opensRange]
      exact AlgebraicGeometry.Scheme.Hom.opensRange_of_isIso _
    have hΓW : Function.Injective
          ⇑(a.app (e.inv ''ᵁ (⊤ : (AlgebraicGeometry.Spec R).Opens))) ∧
        Function.Exact ⇑(a.app (e.inv ''ᵁ (⊤ : (AlgebraicGeometry.Spec R).Opens)))
          ⇑(b.app (e.inv ''ᵁ (⊤ : (AlgebraicGeometry.Spec R).Opens))) ∧
        Function.Surjective
          ⇑(b.app (e.inv ''ᵁ (⊤ : (AlgebraicGeometry.Spec R).Opens))) := by
      rw [htop]
      exact hΓ
    have hS₂ : S₂.ShortExact :=
      ModuleCat.shortComplex_shortExact S₂ hΓW.2.1 hΓW.1 hΓW.2.2
    have hepi₂ : Epi S₂.g := hS₂.epi_g
    have hqS₁ : S₁.X₁.IsQuasicoherent := by
      show ((AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv).obj M₁).IsQuasicoherent
      infer_instance
    have hqS₂ : S₁.X₂.IsQuasicoherent := by
      show ((AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv).obj M₂).IsQuasicoherent
      infer_instance
    have hqS₃ : S₁.X₃.IsQuasicoherent := by
      show ((AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv).obj M₃).IsQuasicoherent
      infer_instance
    have htil : (S₂.map (AlgebraicGeometry.tilde.functor R)).ShortExact := by
      have hmono : Mono ((AlgebraicGeometry.tilde.functor R).map S₂.f) := by
        apply (SheafOfModules.forget _).mono_of_mono_map
        apply PresheafOfModules.mono_of_injective
        intro V s t h
        apply Subtype.ext
        funext x
        apply IsLocalizedModule.map_injective x.1.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl S₂.X₁)
          (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl S₂.X₂) S₂.f.hom
          hS₂.moduleCat_injective_f
        exact congrArg (fun z => z.1 x) h
      have hexact : (S₂.map (AlgebraicGeometry.tilde.functor R)).Exact :=
        hS₂.exact.map_of_epi_of_preservesCokernel (AlgebraicGeometry.tilde.functor R)
          hS₂.epi_g inferInstance
      have hepi : Epi ((AlgebraicGeometry.tilde.functor R).map S₂.g) := inferInstance
      exact ShortComplex.ShortExact.mk' hexact hmono hepi
    have htil' : (S₁.map (AlgebraicGeometry.moduleSpecΓFunctor ⋙
        AlgebraicGeometry.tilde.functor R)).ShortExact := by
      simpa only [ShortComplex.map_comp] using htil
    have h1 : IsIso (S₁.mapNatTrans
        AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans).τ₁ := by
      simp only [ShortComplex.mapNatTrans_τ₁]
      show IsIso S₁.X₁.fromTildeΓ
      infer_instance
    have h2 : IsIso (S₁.mapNatTrans
        AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans).τ₂ := by
      simp only [ShortComplex.mapNatTrans_τ₂]
      show IsIso S₁.X₂.fromTildeΓ
      infer_instance
    have h3 : IsIso (S₁.mapNatTrans
        AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans).τ₃ := by
      simp only [ShortComplex.mapNatTrans_τ₃]
      show IsIso S₁.X₃.fromTildeΓ
      infer_instance
    have hφ : IsIso (S₁.mapNatTrans
        AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans) :=
      ShortComplex.isIso_of_isIso _
    have hS₁ : S₁.ShortExact :=
      (ShortComplex.shortExact_iff_of_iso (asIso (S₁.mapNatTrans
        AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans))).mp htil'
    have α : AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv ⋙
          AlgebraicGeometry.Scheme.Modules.restrictFunctor e.hom ≅ 𝟭 Y.Modules :=
      (AlgebraicGeometry.Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
        AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr
          (show e.hom ≫ e.inv = 𝟙 Y from e.hom_inv_id) ≪≫
        AlgebraicGeometry.Scheme.Modules.restrictFunctorId
    have hfaith : (AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv).Faithful :=
      CategoryTheory.Functor.Faithful.of_comp_iso α
    exact CategoryTheory.ShortExact.reflects_shortExact_of_faithful
      (AlgebraicGeometry.Scheme.Modules.restrictFunctor e.inv) hS₁
  -- Restricting to a member of the cover gives a short exact complex there:
  -- its global sections are the sections over that member of the cover.
  have restricted_case : ∀ j, ((ShortComplex.mk f g hcomp).map
      (AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι)).ShortExact := by
    intro j
    have hI : IsAffine ((U j : X.Opens) : Scheme.{u}) := haffine j
    have hΓj : Function.Injective
          ⇑(f.app ((U j).ι ''ᵁ (⊤ : ((U j : X.Opens) : Scheme.{u}).Opens))) ∧
        Function.Exact ⇑(f.app ((U j).ι ''ᵁ (⊤ : ((U j : X.Opens) : Scheme.{u}).Opens)))
          ⇑(g.app ((U j).ι ''ᵁ (⊤ : ((U j : X.Opens) : Scheme.{u}).Opens))) ∧
        Function.Surjective
          ⇑(g.app ((U j).ι ''ᵁ (⊤ : ((U j : X.Opens) : Scheme.{u}).Opens))) := by
      rw [AlgebraicGeometry.Scheme.Opens.ι_image_top]
      exact hsections j
    exact affine_case ((U j : X.Opens) : Scheme.{u})
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι).obj F₁)
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι).obj F₂)
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι).obj F₃)
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι).map f)
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι).map g)
      (by rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_zero])
      hΓj
  -- Every point lies in some member of the cover.
  have choose : ∀ x : X, ∃ j, x ∈ U j := by
    intro x
    have hx' : x ∈ (⊤ : X.Opens) := trivial
    rw [← hcover] at hx'
    exact TopologicalSpace.Opens.mem_iSup.mp hx'
  -- Assemble: forget the module structure (a faithful functor), then check
  -- exactness, monomorphy and epimorphy on stalks. At a point `x`, choose a
  -- cover member `U j ∋ x`; the restricted complex is short exact there by
  -- `restricted_case`, and its stalk at `⟨x, hxj⟩` is transported to the stalk
  -- at `x` along `restrictStalkNatIso`.
  refine CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf) ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · -- Exactness: transport the restricted stalk complex's exactness along
    -- the componentwise stalk isomorphisms.
    refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr ?_
    intro x
    obtain ⟨j, hxj⟩ := choose x
    have h1 := TauCeti.SheafOfModules.shortExact_map_toSheaf (restricted_case j)
    have h2stalk := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp h1.exact
    have h2exact := h2stalk ⟨x, hxj⟩
    exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₁)
      ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₂)
      ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₃)
      ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).hom.naturality f).symm
      ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).hom.naturality g).symm)).mp
      h2exact
  · -- Monomorphy: the stalk map is, up to the stalk isomorphisms, the stalk of
    -- the restricted complex's first map, which is mono.
    refine (TopCat.Presheaf.mono_iff_stalk_mono _).2 ?_
    intro x
    obtain ⟨j, hxj⟩ := choose x
    have hmonoU := (TauCeti.SheafOfModules.shortExact_map_toSheaf (restricted_case j)).mono_f
    have hmid := @TopCat.Presheaf.stalk_mono_of_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (TauCeti.SheafOfModules.shortExact_map_toSheaf (restricted_case j)).mono_f ⟨x, hxj⟩
    have hnat := (AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).hom.naturality f
    have step1 : ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₁).hom ≫
        ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f) =
      ((AlgebraicGeometry.Scheme.Modules.restrictFunctor (U j).ι ⋙
          AlgebraicGeometry.Scheme.Modules.toPresheaf ((U j : X.Opens) : Scheme.{u}) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ⟨x, hxj⟩).map f) ≫
        ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₂).hom :=
      hnat.symm
    have hm2h : Mono ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₂).hom := by
      infer_instance
    have hcompM : Mono (((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₁).hom ≫
        ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)) := by
      rw [step1]
      exact mono_comp' hmid hm2h
    have hm' : Mono ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f) :=
      (CategoryTheory.mono_comp_iff_of_isIso
        ((AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso (U j).ι ⟨x, hxj⟩).app F₁).hom
        ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)).mp hcompM
    exact hm'
  · exact affine_exactness_gluing_epi U f g hcomp choose restricted_case

end HodgeAtoms


#print axioms HodgeAtoms.affine_exactness_gluing
