module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.derived_hom_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.trace_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.direct_image_degree_bound
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackSquareStructureSheafIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "Ls[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "Rs[" f "]" => Stacks.Duality.derivedPushforward f
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]
local notation "Es[" C "," p "]" => Functor.obj Rs[p] As[C,p]
local notation "Os[" X "]" => Scheme.Modules.derivedStructureSheaf X

open Scheme.Modules (derivedPullbackComp derivedPushforwardBaseChange
  derivedPullbackStructureSheafIso derivedPullbackStructureSheafIso_comp)

/-- The chase showing that the traces on two affine opens agree after restriction. -/
private theorem trace_compat_chase {A A' A'' B B' B'' : Type*} [Category* A] [Category* A']
    [Category* A''] [Category* B] [Category* B'] [Category* B''] (Rf : A ⥤ B) (Lg : B ⥤ B')
    (Lg' : A ⥤ A') (Rf' : A' ⥤ B') (Lh : B' ⥤ B'') (Lh' : A' ⥤ A'') (Rf'' : A'' ⥤ B'')
    (Lk : B ⥤ B'') (Lk' : A ⥤ A'') (cc : Rf ⋙ Lg ⟶ Lg' ⋙ Rf') (cc' : Rf' ⋙ Lh ⟶ Lh' ⋙ Rf'')
    (cc'' : Rf ⋙ Lk ⟶ Lk' ⋙ Rf'') (κ : Lg ⋙ Lh ⟶ Lk) {a : A} {a' : A'} {a'' : A''}
    (d : Lg'.obj a ⟶ a') (d' : Lh'.obj a' ⟶ a'') (d'' : Lk'.obj a ⟶ a'')
    {o : B} {oU : B'} {oV : B''} (t : Rf'.obj a' ⟶ oU) (t' : Rf''.obj a'' ⟶ oV)
    (δj : Lg.obj o ≅ oU) (δi : Lh.obj oU ≅ oV) (δc : Lk.obj o ≅ oV)
    (h1 : Lh.map (cc.app a ≫ Rf'.map d) ≫ cc'.app a' ≫ Rf''.map d' =
      κ.app (Rf.obj a) ≫ cc''.app a ≫ Rf''.map d'')
    (h2 : cc'.app a' ≫ Rf''.map d' ≫ t' = Lh.map t ≫ δi.hom)
    (h3 : κ.app o ≫ δc.hom = Lh.map δj.hom ≫ δi.hom) :
    Lh.map ((cc.app a ≫ Rf'.map d) ≫ t ≫ δj.inv) ≫ κ.app o =
      κ.app (Rf.obj a) ≫ (cc''.app a ≫ Rf''.map d'') ≫ t' ≫ δc.inv := by
  have h4 : Lh.map δj.inv ≫ κ.app o = δi.hom ≫ δc.inv := by
    have e : Lh.map δj.inv ≫ Lh.map δj.hom ≫ δi.hom = δi.hom := by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have e' : (Lh.map δj.inv ≫ κ.app o) ≫ δc.hom = δi.hom :=
      (Category.assoc _ _ _).trans ((congrArg (Lh.map δj.inv ≫ ·) h3).trans e)
    exact (Iso.eq_comp_inv δc).mpr e'
  have s1 : Lh.map ((cc.app a ≫ Rf'.map d) ≫ t ≫ δj.inv) ≫ κ.app o =
      Lh.map (cc.app a ≫ Rf'.map d) ≫ Lh.map t ≫ Lh.map δj.inv ≫ κ.app o := by
    generalize cc.app a ≫ Rf'.map d = x
    generalize κ.app o = y
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have s2 : Lh.map t ≫ δi.hom ≫ δc.inv = (cc'.app a' ≫ Rf''.map d') ≫ t' ≫ δc.inv := by
    rw [← Category.assoc, ← h2]; simp only [Category.assoc]
  have s3 := congrArg (· ≫ t' ≫ δc.inv) h1
  have s4 : Lh.map (cc.app a ≫ Rf'.map d) ≫ (cc'.app a' ≫ Rf''.map d') ≫ t' ≫ δc.inv =
      (Lh.map (cc.app a ≫ Rf'.map d) ≫ cc'.app a' ≫ Rf''.map d') ≫ t' ≫ δc.inv := by
    simp only [Category.assoc]
  have s5 : (κ.app (Rf.obj a) ≫ cc''.app a ≫ Rf''.map d'') ≫ t' ≫ δc.inv =
      κ.app (Rf.obj a) ≫ (cc''.app a ≫ Rf''.map d'') ≫ t' ≫ δc.inv := by
    simp only [Category.assoc]
  rw [s1, h4, s2, s4]
  exact s3.trans s5

set_option quotPrecheck false in
/-- The trace over an affine open, read as a map between derived pullbacks. -/
local notation "Ψ[" tr "," q "," r "," j "," k "," sq "," hq "]" =>
  ((derivedPushforwardBaseChange q r j k ⟨CommSq.w (IsPullback.toCommSq sq)⟩).app
      (Functor.obj (DerivedCategory.singleFunctor _ (-1)) ωs[q]) ≫
    CategoryTheory.Functor.map Rs[r] (schemeShiftedLinePullback q r j k sq hq)) ≫
    @SchemeNodalTraceFamily.trace tr _ _ r (PrestableFamily.of_isPullback sq) ≫
    (derivedPullbackStructureSheafIso j).inv

/-- The traces over two affine opens agree after restriction, for a pasted square. The proof that
the restricted family is prestable is kept in one form, which keeps the check fast. -/
private theorem trace_compat_paste (tr : SchemeNodalTraceFamily.{u})
    (hBC : ∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
      [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
      (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
      [CompactSpace T'] [QuasiSeparatedSpace T'], SchemeNodalTraceBaseChangeSquare tr sq)
    {C T U V CU CV : Scheme.{u}} (q : C ⟶ T) [hq : PrestableFamily q]
    (i : V ⟶ U) (j : U ⟶ T) [IsAffine V] [IsAffine U] [CompactSpace CU] [QuasiSeparatedSpace CU]
    (k : CU ⟶ C) (r : CU ⟶ U) (sq : IsPullback k r q j)
    (k₀ : CV ⟶ CU) (r₁ : CV ⟶ V) (sq₀ : IsPullback k₀ r₁ r i) :
    Ls[i].map Ψ[tr,q,r,j,k,sq,hq] ≫ (derivedPullbackComp i j).hom.app Os[T] =
      (derivedPullbackComp i j).hom.app Es[C,q] ≫
        Ψ[tr,q,r₁,(i ≫ j),(k₀ ≫ k),(sq₀.paste_horiz sq),hq] :=
  trace_compat_chase Rs[q] Ls[j] Ls[k] Rs[r] Ls[i] Ls[k₀] Rs[r₁] Ls[i ≫ j] Ls[k₀ ≫ k]
    (derivedPushforwardBaseChange q r j k ⟨sq.w⟩)
    (derivedPushforwardBaseChange r r₁ i k₀ ⟨sq₀.w⟩)
    (derivedPushforwardBaseChange q r₁ (i ≫ j) (k₀ ≫ k) ⟨(sq₀.paste_horiz sq).w⟩)
    (derivedPullbackComp i j).hom
    (schemeShiftedLinePullback q r j k sq hq) (schemeShiftedLinePullback r r₁ i k₀ sq₀ (PrestableFamily.of_isPullback sq))
    (schemeShiftedLinePullback q r₁ (i ≫ j) (k₀ ≫ k) (sq₀.paste_horiz sq) hq)
    (@SchemeNodalTraceFamily.trace tr _ _ r (PrestableFamily.of_isPullback sq))
    (@SchemeNodalTraceFamily.trace tr _ _ r₁ (PrestableFamily.of_isPullback (sq₀.paste_horiz sq)))
    (derivedPullbackStructureSheafIso j)
    (derivedPullbackStructureSheafIso i) (derivedPullbackStructureSheafIso (i ≫ j))
    (nodalTraceComparison_paste q j k r sq i k₀ r₁ sq₀)
    (haveI := PrestableFamily.of_isPullback sq; (hBC r i k₀ r₁ sq₀).eq)
    (derivedPullbackStructureSheafIso_comp i j)

/-- The traces over two affine opens agree after restriction to the smaller one. -/
private theorem trace_compat (tr : SchemeNodalTraceFamily.{u})
    (hBC : ∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
      [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
      (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
      [CompactSpace T'] [QuasiSeparatedSpace T'], SchemeNodalTraceBaseChangeSquare tr sq)
    {C T U V CU CV : Scheme.{u}} (q : C ⟶ T) [hq : PrestableFamily q]
    (i : V ⟶ U) (j : U ⟶ T) [IsAffine V] [IsAffine U]
    (k : CU ⟶ C) (r : CU ⟶ U) (sq : IsPullback k r q j)
    (k₁ : CV ⟶ C) (r₁ : CV ⟶ V) (sq₁ : IsPullback k₁ r₁ q (i ≫ j)) :
    Ls[i].map Ψ[tr,q,r,j,k,sq,hq] ≫ (derivedPullbackComp i j).hom.app Os[T] =
      (derivedPullbackComp i j).hom.app Es[C,q] ≫ Ψ[tr,q,r₁,(i ≫ j),k₁,sq₁,hq] := by
  have : CompactSpace CU :=
    have : PrestableFamily r := PrestableFamily.of_isPullback sq
    QuasiCompact.compactSpace_of_compactSpace r
  have : QuasiSeparatedSpace CU :=
    have : PrestableFamily r := PrestableFamily.of_isPullback sq
    quasiSeparatedSpace_of_quasiSeparated r
  obtain ⟨k₀, hk, sq₀⟩ : ∃ k₀ : CV ⟶ CU, k₀ ≫ k = k₁ ∧ IsPullback k₀ r₁ r i :=
    ⟨_, sq.lift_fst _ _ _, IsPullback.of_right' sq₁ sq⟩
  subst hk
  obtain rfl : sq₁ = sq₀.paste_horiz sq := Subsingleton.elim _ _
  exact trace_compat_paste tr hBC q i j k r sq k₀ r₁ sq₀

/-- The derived pullback along the identity is faithful. -/
private theorem map_id_injective {T : Scheme.{u}} {E F : DerivedCategory T.Modules} {a b : E ⟶ F}
    (h : Ls[𝟙 T].map a = Ls[𝟙 T].map b) : a = b := by
  let ι := schemeDerivedPullbackId T
  have ha := ι.hom.naturality a
  have hb := ι.hom.naturality b
  rw [← cancel_epi (ι.hom.app E)]
  exact ha.symm.trans ((congrArg (· ≫ ι.hom.app F) h).trans hb)

/-- For a prestable family over any base there is exactly one trace that restricts to the given
traces over the affine opens. -/
private theorem existsUnique_trace (tr : SchemeNodalTraceFamily.{u})
    (hBC : ∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
      [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
      (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
      [CompactSpace T'] [QuasiSeparatedSpace T'], SchemeNodalTraceBaseChangeSquare tr sq)
    {C T : Scheme.{u}} (q : C ⟶ T) [hq : PrestableFamily q] :
    ∃! τ : Es[C,q] ⟶ Os[T], ∀ {U C' : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U]
      (k : C' ⟶ C) (r : C' ⟶ U) (sq : IsPullback k r q j),
      Ls[j].map τ = Ψ[tr,q,r,j,k,sq,hq] := by
  have := isLE_nodalDirectImage q
  have hind : ∀ {U C₁ C₂ : Scheme.{u}} (j : U ⟶ T) [IsAffine U]
      (k₁ : C₁ ⟶ C) (r₁ : C₁ ⟶ U) (sq₁ : IsPullback k₁ r₁ q j)
      (k₂ : C₂ ⟶ C) (r₂ : C₂ ⟶ U) (sq₂ : IsPullback k₂ r₂ q j),
      Ψ[tr,q,r₁,j,k₁,sq₁,hq] = Ψ[tr,q,r₂,j,k₂,sq₂,hq] := by
    intro U C₁ C₂ j _ k₁ r₁ sq₁ k₂ r₂ sq₂
    let sq₃ := IsPullback.of_hasPullback q (𝟙 U ≫ j)
    have e1 := trace_compat tr hBC q (𝟙 U) j k₁ r₁ sq₁ _ _ sq₃
    have e2 := trace_compat tr hBC q (𝟙 U) j k₂ r₂ sq₂ _ _ sq₃
    exact map_id_injective ((cancel_mono _).mp (e1.trans e2.symm))
  obtain ⟨τ, hτ, hu⟩ := existsUnique_hom_derivedPullback_of_affine Es[C,q]
    (SheafOfModules.unit T.ringCatSheaf)
    (fun {U} j _ _ => Ψ[tr,q,(pullback.snd q j),j,(pullback.fst q j),
      (IsPullback.of_hasPullback q j),hq])
    (fun {V U} i j _ _ _ _ => trace_compat tr hBC q i j _ _ _ _ _ _)
  refine ⟨τ, fun {U C'} j _ _ k r sq => (hτ j).trans (hind j _ _ _ k r sq), fun τ' h' => ?_⟩
  exact hu τ' fun {U} j _ _ => h' j _ _ (IsPullback.of_hasPullback q j)

/-- A family of traces with the base change equation on compact quasi-separated bases agrees there
with a family that satisfies the base change equation for every affine open of every base. -/
theorem exists_schemeNodalTraceFamily_open_extension (tr : SchemeNodalTraceFamily.{u})
    (hBC : ∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
      [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
      (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
      [CompactSpace T'] [QuasiSeparatedSpace T'], SchemeNodalTraceBaseChangeSquare tr sq) :
    ∃ tr' : SchemeNodalTraceFamily.{u},
      (∀ {T C : Scheme.{u}} (q : C ⟶ T) [CompactSpace T] [QuasiSeparatedSpace T]
        [PrestableFamily q], tr'.trace q = tr.trace q) ∧
      ∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [PrestableFamily p] (g : T' ⟶ T) [IsOpenImmersion g]
        [IsAffine T'] (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g),
        SchemeNodalTraceBaseChangeSquare tr' sq := by
  obtain ⟨tr', htr'⟩ : ∃ tr' : SchemeNodalTraceFamily.{u}, ∀ {T C : Scheme.{u}} (q : C ⟶ T)
      [hq : PrestableFamily q] {U C' : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U]
      (k : C' ⟶ C) (r : C' ⟶ U) (sq : IsPullback k r q j),
      Ls[j].map (tr'.trace q) = Ψ[tr,q,r,j,k,sq,hq] :=
    ⟨{ trace := fun {T C} q hq => (existsUnique_trace tr hBC q).choose },
      fun {T C} q hq => (existsUnique_trace tr hBC q).choose_spec.1⟩
  have hcpt : ∀ {T C : Scheme.{u}} (q : C ⟶ T) [CompactSpace T] [QuasiSeparatedSpace T]
      [PrestableFamily q], tr'.trace q = tr.trace q := by
    intro T C q _ _ hq
    have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace q
    have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated q
    refine (existsUnique_trace tr hBC q).unique (htr' q) fun {U C'} j _ _ k r sq => ?_
    have h := (hBC q j k r sq).eq
    have h' := (Category.assoc _ _ _).trans h
    exact ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr h')).symm
  refine ⟨tr', hcpt, ?_⟩
  intro C T C' T' p hp g _ _ k r sq
  have hr : PrestableFamily r := PrestableFamily.of_isPullback sq
  have h := htr' p g k r sq
  rw [← hcpt r] at h
  have h' := (Iso.comp_inv_eq _).mp ((Category.assoc _ _ _).trans h.symm)
  exact ⟨(Category.assoc _ _ _).symm.trans h'⟩

end HodgeAtoms
