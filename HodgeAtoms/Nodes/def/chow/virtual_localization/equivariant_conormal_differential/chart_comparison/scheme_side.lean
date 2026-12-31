module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The section of the conormal sheaf built from a section of the pulled-back ideal sheaf

The scheme side of the canonical chart comparison of the conormal module: for a closed immersion
`j`, a flat `ρ` and a commutative square `t ≫ ρ = q ≫ j`, the function and the conormal section
given by a section of `ρ^* ker j`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace HodgeAtoms

/-- The global function of a section of `ρ^* ker j`. -/
local notation3 (prettyPrint := false) "fb(" W ", " ρ ", " j ") " s:max =>
  (show Γ(W, ⊤) from Scheme.Modules.Hom.app
    (CategoryStruct.comp
      (CategoryTheory.Functor.map (Scheme.Modules.pullback ρ)
        (Scheme.IdealSheafData.sheafι (Scheme.Hom.ker j)))
      (Iso.hom (Scheme.Modules.pullbackObjUnitIso ρ))) ⊤ s)

/-- The conormal section on the source of `t` built from a section of `ρ^* ker j`. -/
local notation3 (prettyPrint := false) "cs(" t ", " ρ ", " q ", " j ", " w ") " s:max =>
  Scheme.Modules.Hom.app
    (CategoryTheory.Functor.map (Scheme.Modules.pullback q)
      (Iso.inv (Scheme.Hom.conormalObjIsoPullbackKer j))) ⊤
    (Scheme.Modules.Hom.app
      (schemeModulePullbackSquare t ρ q j w (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤
      (Scheme.Hom.pullbackSections t
        (CategoryTheory.Functor.obj (Scheme.Modules.pullback ρ)
          (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤ s))

variable {U UF W T : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j] (ρ : W ⟶ U)

omit [IsClosedImmersion j] in
/-- The function of a section, through the comparison with the inverse-image ideal sheaf. -/
theorem conormalFunction_eq_sheafι (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) :
    fb(W, ρ, j) s =
      (j.ker.comap ρ).sheafι.app ⊤ ((j.ker.pullbackSheafHom ρ).app ⊤ s) :=
  (congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ s)
    (Scheme.IdealSheafData.pullbackSheafHom_sheafι (I := j.ker) (g := ρ))).symm

omit [IsClosedImmersion j] in
/-- Along a flat morphism a section of the pulled-back ideal sheaf is determined by its
function. -/
theorem conormalFunction_injective [Flat ρ] :
    Function.Injective (fun s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤) =>
      fb(W, ρ, j) s) := by
  intro s s' h
  have h' : (j.ker.comap ρ).sheafι.app ⊤ ((j.ker.pullbackSheafHom ρ).app ⊤ s) =
      (j.ker.comap ρ).sheafι.app ⊤ ((j.ker.pullbackSheafHom ρ).app ⊤ s') := by
    rw [← conormalFunction_eq_sheafι, ← conormalFunction_eq_sheafι]
    exact h
  have := (j.ker.comap ρ).sheafι_app_injective ⊤ h'
  have hIso : IsIso ((j.ker.pullbackSheafHom ρ).app ⊤) :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance) ⊤
  exact (ConcreteCategory.bijective_of_isIso ((j.ker.pullbackSheafHom ρ).app ⊤)).1 this

omit [IsClosedImmersion j] in
/-- Along a flat morphism the functions of sections of the pulled-back ideal sheaf are exactly the
functions in the inverse-image ideal. -/
theorem exists_conormalFunction_eq_iff [Flat ρ] (b : Γ(W, ⊤)) :
    (∃ s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤), fb(W, ρ, j) s = b) ↔
      b ∈ (j.ker.comap ρ).sections ⊤ := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [conormalFunction_eq_sheafι]
    exact (j.ker.comap ρ).sheafι_app_mem ⊤ _
  · intro hb
    have hIso : IsIso ((j.ker.pullbackSheafHom ρ).app ⊤) :=
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance) ⊤
    obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso ((j.ker.pullbackSheafHom ρ).app ⊤)).2
      ((j.ker.comap ρ).sectionMk b hb)
    refine ⟨s, ?_⟩
    rw [conormalFunction_eq_sheafι, hs]
    exact (j.ker.comap ρ).sheafι_app_sectionMk b hb

omit [IsClosedImmersion j] in
/-- The function of a multiple is the multiple of the function. -/
theorem conormalFunction_smul (a : Γ(W, ⊤))
    (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) :
    fb(W, ρ, j) (a • s) = a * fb(W, ρ, j) s :=
  Scheme.Modules.Hom.app_smul _ a s

variable (t : T ⟶ W) (q : T ⟶ UF) (w : t ≫ ρ = q ≫ j)

include w in
/-- Functions in the inverse-image ideal vanish after pullback to a scheme lying over the closed
subscheme. -/
theorem appTop_eq_zero_of_mem_comap_ker (a : Γ(W, ⊤)) (ha : a ∈ (j.ker.comap ρ).sections ⊤) :
    t.appTop a = 0 := by
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback j (IsPullback.of_hasPullback ρ j),
    Scheme.Hom.mem_ker_sections_iff] at ha
  have h : t = pullback.lift t q w ≫ pullback.fst ρ j := (pullback.lift_fst _ _ _).symm
  rw [h, Scheme.Hom.comp_appTop]
  exact (congrArg _ ha).trans (map_zero (pullback.lift t q w).appTop.hom)

/-- The conormal section is additive. -/
theorem conormalSection_add (s s' : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) :
    cs(t, ρ, q, j, w) (s + s') = cs(t, ρ, q, j, w) s + cs(t, ρ, q, j, w) s' := by
  erw [map_add, map_add, map_add]

/-- The conormal section of zero is zero. -/
theorem conormalSection_zero :
    cs(t, ρ, q, j, w) (0 : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) = 0 := by
  erw [map_zero, map_zero, map_zero]

/-- The conormal section is semilinear over the pullback of functions. -/
theorem conormalSection_smul (a : Γ(W, ⊤))
    (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) :
    cs(t, ρ, q, j, w) (a • s) = (t.appTop a : Γ(T, ⊤)) • cs(t, ρ, q, j, w) s := by
  erw [(Scheme.Hom.pullbackSections t _ ⊤).map_smulₛₗ, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.Hom.app_smul]
  rfl

include w in
/-- A section whose function lies in the square of the inverse-image ideal has vanishing conormal
section. -/
theorem conormalSection_eq_zero_of_mem_sq [Flat ρ]
    (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤))
    (hs : fb(W, ρ, j) s ∈ ((j.ker.comap ρ).sections ⊤) ^ 2) :
    cs(t, ρ, q, j, w) s = 0 := by
  have key : ∀ x ∈ ((j.ker.comap ρ).sections ⊤) ^ 2,
      ∃ m : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤),
        fb(W, ρ, j) m = x ∧ cs(t, ρ, q, j, w) m = 0 := by
    intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨m, hm⟩ := (exists_conormalFunction_eq_iff j ρ b).2 hb
      refine ⟨a • m, ?_, ?_⟩
      · rw [conormalFunction_smul, hm]
      · rw [conormalSection_smul, appTop_eq_zero_of_mem_comap_ker j ρ t q w a ha, zero_smul]
    · obtain ⟨m, hm, hm0⟩ := hx
      obtain ⟨n, hn, hn0⟩ := hy
      refine ⟨m + n, ?_, ?_⟩
      · exact (map_add _ m n).trans (congrArg₂ (· + ·) hm hn)
      · rw [conormalSection_add, hm0, hn0, add_zero]
  obtain ⟨m, hm, hm0⟩ := key _ hs
  have : m = s := conormalFunction_injective j ρ hm
  rwa [this] at hm0

/-- Replacing a chart by a finer one does not change the function, up to pullback, nor the conormal
section. -/
theorem exists_conormalSection_refine {W' : Scheme.{u}} (ρ' : W' ⟶ W) (t' : T ⟶ W')
    (w' : t' ≫ ρ' ≫ ρ = q ≫ j) (w : (t' ≫ ρ') ≫ ρ = q ≫ j)
    (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) :
    ∃ s' : Γ((Scheme.Modules.pullback (ρ' ≫ ρ)).obj j.ker.sheaf, ⊤),
      fb(W', ρ' ≫ ρ, j) s' = ρ'.appTop (fb(W, ρ, j) s) ∧
        cs(t', ρ' ≫ ρ, q, j, w') s' = cs(t' ≫ ρ', ρ, q, j, w) s := by
  refine ⟨((Scheme.Modules.pullbackComp ρ' ρ).hom.app j.ker.sheaf).app ⊤
    (Scheme.Hom.pullbackSections ρ' ((Scheme.Modules.pullback ρ).obj j.ker.sheaf) ⊤ s), ?_, ?_⟩
  · have hm : (Scheme.Modules.pullbackComp ρ' ρ).hom.app j.ker.sheaf ≫
          (Scheme.Modules.pullback (ρ' ≫ ρ)).map j.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso (ρ' ≫ ρ)).hom =
        (Scheme.Modules.pullback ρ').map ((Scheme.Modules.pullback ρ).map j.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso ρ).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso ρ').hom := by
      have hn := (Scheme.Modules.pullbackComp ρ' ρ).hom.naturality j.ker.sheafι
      rw [← Scheme.Modules.pullbackObjUnitIso_comp ρ' ρ, Functor.map_comp, Category.assoc]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun m => m ≫ ((Scheme.Modules.pullbackComp ρ' ρ).inv.app _ ≫
        (Scheme.Modules.pullback ρ').map (Scheme.Modules.pullbackObjUnitIso ρ).hom ≫
          (Scheme.Modules.pullbackObjUnitIso ρ').hom)) hn.symm).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg _ ?_)
      erw [Iso.hom_inv_id_app_assoc]
    refine (congr($(hm).app ⊤ (Scheme.Hom.pullbackSections ρ'
      ((Scheme.Modules.pullback ρ).obj j.ker.sheaf) ⊤ s))).trans ?_
    refine (congrArg ((Scheme.Modules.pullbackObjUnitIso ρ').hom.app ⊤)
      (Scheme.Hom.pullbackSections_naturality ρ' _ ⊤
        ((Scheme.Modules.pullback ρ).map j.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso ρ).hom) s)).trans ?_
    have h := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε ρ' ⊤
      (fb(W, ρ, j) s)
    simp only [Scheme.Modules.sectionsFunctor_ε] at h
    exact h
  · have hm : (Scheme.Modules.pullbackComp t' ρ').inv.app
          ((Scheme.Modules.pullback ρ).obj j.ker.sheaf) ≫
          (Scheme.Modules.pullback t').map
            ((Scheme.Modules.pullbackComp ρ' ρ).hom.app j.ker.sheaf) ≫
            (schemeModulePullbackSquare t' (ρ' ≫ ρ) q j w' j.ker.sheaf) =
        schemeModulePullbackSquare (t' ≫ ρ') ρ q j w j.ker.sheaf := by
      rw [schemeModulePullbackSquare_def, schemeModulePullbackSquare_def,
        Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
        Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
        Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
        Iso.inv_hom_id_app_assoc]
      simp [Scheme.Modules.pullbackCongr, eqToHom_app]
    have e : Scheme.Hom.pullbackSections t' _ ⊤
          (((Scheme.Modules.pullbackComp ρ' ρ).hom.app j.ker.sheaf).app ⊤
            (Scheme.Hom.pullbackSections ρ' ((Scheme.Modules.pullback ρ).obj j.ker.sheaf) ⊤ s)) =
        ((Scheme.Modules.pullback t').map
            ((Scheme.Modules.pullbackComp ρ' ρ).hom.app j.ker.sheaf)).app ⊤
          (((Scheme.Modules.pullbackComp t' ρ').inv.app
              ((Scheme.Modules.pullback ρ).obj j.ker.sheaf)).app ⊤
            (Scheme.Hom.pullbackSections (t' ≫ ρ')
              ((Scheme.Modules.pullback ρ).obj j.ker.sheaf) ⊤ s)) := by
      refine (Scheme.Hom.pullbackSections_naturality t' _ ⊤
        ((Scheme.Modules.pullbackComp ρ' ρ).hom.app j.ker.sheaf) _).symm.trans ?_
      exact congrArg _ (Scheme.Hom.pullbackSections_comp ρ'
        ((Scheme.Modules.pullback ρ).obj j.ker.sheaf) ⊤ t' s).symm
    refine congrArg _ ?_
    refine (congrArg ((schemeModulePullbackSquare t' (ρ' ≫ ρ) q j w' j.ker.sheaf).app ⊤)
      e).trans ?_
    exact congr($(hm).app ⊤ (Scheme.Hom.pullbackSections (t' ≫ ρ')
      ((Scheme.Modules.pullback ρ).obj j.ker.sheaf) ⊤ s))

/-- The conormal section commutes with pullback along a morphism of test schemes. -/
theorem conormalSection_naturality {T' : Scheme.{u}} (g : T' ⟶ T)
    (w' : (g ≫ t) ≫ ρ = (g ≫ q) ≫ j)
    (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) :
    ((Scheme.Modules.pullbackComp g q).hom.app j.conormal.obj).app ⊤
        (Scheme.Hom.pullbackSections g ((Scheme.Modules.pullback q).obj j.conormal.obj) ⊤
          (cs(t, ρ, q, j, w) s)) =
      cs(g ≫ t, ρ, g ≫ q, j, w') s := by
  let I := j.ker.sheaf
  let M := (Scheme.Modules.pullback ρ).obj I
  let φ := j.conormalObjIsoPullbackKer.inv
  have key : ∀ (k : T ⟶ U) (e : t ≫ ρ = k),
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr e).hom.app I) ≫
          (Scheme.Modules.pullbackComp g k).hom.app I =
        (Scheme.Modules.pullbackComp g (t ≫ ρ)).hom.app I ≫
          (Scheme.Modules.pullbackCongr (by rw [e] : g ≫ t ≫ ρ = g ≫ k)).hom.app I := by
    intro k e
    subst e
    simp [Scheme.Modules.pullbackCongr]
  have h₁ := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
    g q j (k := g ≫ q) rfl I
  have h₂ := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app g t ρ I
  have hsq : (Scheme.Modules.pullback g).map (schemeModulePullbackSquare t ρ q j w I) ≫
        (Scheme.Modules.pullbackComp g q).hom.app ((Scheme.Modules.pullback j).obj I) =
      (Scheme.Modules.pullbackComp g t).hom.app M ≫
        schemeModulePullbackSquare (g ≫ t) ρ (g ≫ q) j w' I := by
    have h₃ : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp q j).inv.app I) ≫
          (Scheme.Modules.pullbackComp g q).hom.app ((Scheme.Modules.pullback j).obj I) =
        (Scheme.Modules.pullbackComp g (q ≫ j)).hom.app I ≫
          (Scheme.Modules.pullbackCongr (Category.assoc g q j).symm).hom.app I ≫
            (Scheme.Modules.pullbackComp (g ≫ q) j).inv.app I := by
      rw [h₁]
      simp [Scheme.Modules.pullbackCongr]
    rw [schemeModulePullbackSquare_def, schemeModulePullbackSquare_def,
      Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
      Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, h₃, reassoc_of% (key _ w), reassoc_of% h₂]
    simp [Scheme.Modules.pullbackCongr, eqToHom_app]
    rfl
  have hm : (Scheme.Modules.pullbackComp g t).inv.app M ≫
        (Scheme.Modules.pullback g).map (schemeModulePullbackSquare t ρ q j w I) ≫
          (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback q).map φ) ≫
            (Scheme.Modules.pullbackComp g q).hom.app j.conormal.obj =
      schemeModulePullbackSquare (g ≫ t) ρ (g ≫ q) j w' I ≫
        (Scheme.Modules.pullback (g ≫ q)).map φ := by
    have hnat : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback q).map φ) ≫
          (Scheme.Modules.pullbackComp g q).hom.app j.conormal.obj =
        (Scheme.Modules.pullbackComp g q).hom.app ((Scheme.Modules.pullback j).obj I) ≫
          (Scheme.Modules.pullback (g ≫ q)).map φ :=
      (Scheme.Modules.pullbackComp g q).hom.naturality φ
    rw [hnat, reassoc_of% hsq, Iso.inv_hom_id_app_assoc]
  have e : Scheme.Hom.pullbackSections g ((Scheme.Modules.pullback q).obj j.conormal.obj) ⊤
        (cs(t, ρ, q, j, w) s) =
      ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback q).map φ)).app ⊤
        (((Scheme.Modules.pullback g).map (schemeModulePullbackSquare t ρ q j w I)).app ⊤
          (((Scheme.Modules.pullbackComp g t).inv.app M).app ⊤
            (Scheme.Hom.pullbackSections (g ≫ t) M ⊤ s))) := by
    refine (Scheme.Hom.pullbackSections_naturality g _ ⊤
      ((Scheme.Modules.pullback q).map φ) _).symm.trans (congrArg _ ?_)
    refine (Scheme.Hom.pullbackSections_naturality g _ ⊤
      (schemeModulePullbackSquare t ρ q j w I) _).symm.trans (congrArg _ ?_)
    exact (Scheme.Hom.pullbackSections_comp t M ⊤ g s).symm
  refine (congrArg (((Scheme.Modules.pullbackComp g q).hom.app j.conormal.obj).app ⊤) e).trans ?_
  exact congr($(hm).app ⊤ (Scheme.Hom.pullbackSections (g ≫ t) M ⊤ s))

/-- Restriction on the big site of `UF` carries the conormal section of a commutative square to
that of the restricted square. -/
theorem bigSectionsRestrict_conormalSection {T' : Scheme.{u}} (g : T' ⟶ T) (q' : T' ⟶ UF)
    (hq : g ≫ q = q') (t' : T' ⟶ W) (ht : t' = g ≫ t) (w' : t' ≫ ρ = q' ≫ j)
    (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤)) :
    Scheme.Modules.bigSectionsRestrict j.conormal.obj
        (Over.homMk (U := Over.mk q') (V := Over.mk q) g hq) (cs(t, ρ, q, j, w) s) =
      cs(t', ρ, q', j, w') s := by
  subst hq ht
  refine (Scheme.Modules.bigSectionsRestrict_apply (S := UF) (F := j.conormal.obj)
    (T := Over.mk (g ≫ q)) (T' := Over.mk q) (Over.homMk g rfl) _).trans ?_
  refine Eq.trans ?_ (conormalSection_naturality j ρ t q w g w' s)
  simp [Scheme.Modules.pullbackCongr]
  rfl

/-- Over affine schemes the conormal sections generate the sections of the conormal sheaf on the
test scheme. -/
theorem span_conormalSection_eq_top [IsAffine W] [IsAffine T] :
    Submodule.span Γ(T, ⊤) (Set.range
      (fun s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤) => cs(t, ρ, q, j, w) s)) =
      ⊤ := by
  let M := (Scheme.Modules.pullback ρ).obj j.ker.sheaf
  have hle : (⊤ : T.Opens) ≤ t ⁻¹ᵁ ⊤ := le_rfl
  let _ : Algebra Γ(W, ⊤) Γ(T, ⊤) := (t.appLE ⊤ ⊤ hle).hom.toAlgebra
  let _ : Module Γ(W, ⊤) Γ((Scheme.Modules.pullback t).obj M, ⊤) :=
    Module.compHom _ (algebraMap Γ(W, ⊤) Γ(T, ⊤))
  have : IsScalarTower Γ(W, ⊤) Γ(T, ⊤) Γ((Scheme.Modules.pullback t).obj M, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  let φ : Γ(M, ⊤) →ₗ[Γ(W, ⊤)] Γ((Scheme.Modules.pullback t).obj M, ⊤) :=
    { toFun := fun s => t.pullbackSectionsLE M ⊤ ⊤ hle s
      map_add' := fun a b => map_add _ a b
      map_smul' := fun a b => (t.pullbackSectionsLE M ⊤ ⊤ hle).map_smulₛₗ a b }
  have hspan : Submodule.span Γ(T, ⊤) (Set.range φ) = ⊤ :=
    (t.isBaseChange_pullbackSectionsLE M (isAffineOpen_top W) (isAffineOpen_top T) hle
      (fun _ => rfl) φ (fun _ => rfl)).span_range_eq_top
  let Φ := schemeModulePullbackSquare t ρ q j w j.ker.sheaf ≫
    (Scheme.Modules.pullback q).map j.conormalObjIsoPullbackKer.inv
  have : IsIso Φ := by
    dsimp only [Φ]
    rw [schemeModulePullbackSquare_def]
    exact (((Scheme.Modules.pullbackCompIsoOfCommSq ⟨w⟩).app j.ker.sheaf) ≪≫
      (Scheme.Modules.pullback q).mapIso j.conormalObjIsoPullbackKer.symm).isIso_hom
  let Φ' : Γ((Scheme.Modules.pullback t).obj M, ⊤) →ₗ[Γ(T, ⊤)]
      Γ((Scheme.Modules.pullback q).obj j.conormal.obj, ⊤) :=
    { toFun := fun x => Φ.app ⊤ x
      map_add' := fun a b => map_add _ a b
      map_smul' := fun a b => Φ.app_smul a b }
  have hΦ : Function.Surjective Φ' := by
    have hIso : IsIso (Φ.app ⊤) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp this) ⊤
    exact (ConcreteCategory.bijective_of_isIso (Φ.app ⊤)).2
  have hr : (fun s : Γ(M, ⊤) => cs(t, ρ, q, j, w) s) = Φ' ∘ φ := by
    funext s
    have h : t.pullbackSectionsLE M ⊤ ⊤ hle s = Scheme.Hom.pullbackSections t M ⊤ s := by
      rw [Scheme.Hom.pullbackSectionsLE_apply]
      have : (homOfLE hle).op = 𝟙 (op (⊤ : T.Opens)) := rfl
      erw [this, CategoryTheory.Functor.map_id]
      rfl
    exact (congrArg Φ' h).symm
  change Submodule.span Γ(T, ⊤) (Set.range (fun s : Γ(M, ⊤) => cs(t, ρ, q, j, w) s)) = ⊤
  rw [hr, Set.range_comp, Submodule.span_image, hspan, Submodule.map_top,
    LinearMap.range_eq_top]
  exact hΦ

/-- A function which lies in a power of an ideal sheaf near a point lies, after multiplication by
a power of a function not vanishing at the point, in that power of the ideal of global
functions. -/
theorem exists_pow_mul_mem_ideal_pow [IsAffine W] (I : W.IdealSheafData) (W' : W.Opens) (y : W)
    (hy : y ∈ W') (b : Γ(W, ⊤)) (n : ℕ)
    (h : W'.ι.appTop b ∈ ((I.comap W'.ι).sections ⊤) ^ n) :
    ∃ f : Γ(W, ⊤), y ∈ W.basicOpen f ∧
      ∃ N : ℕ, f ^ N * b ∈ (I.ideal ⟨⊤, isAffineOpen_top W⟩) ^ n := by
  obtain ⟨f, hfW, hyf⟩ := (isAffineOpen_top W).exists_basicOpen_le (V := W') ⟨y, hy⟩ trivial
  refine ⟨f, hyf, ?_⟩
  let D := W.basicOpen f
  have hD : IsAffineOpen D := (isAffineOpen_top W).basicOpen f
  let i : D.toScheme ⟶ W'.toScheme := W.homOfLE hfW
  have hi : i ≫ W'.ι = D.ι := W.homOfLE_ι hfW
  have hcomap : (I.comap W'.ι).comap i = I.comap D.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hi]
  have h₁ : D.ι.appTop b ∈ ((I.comap D.ι).sections ⊤) ^ n := by
    have hle : ((I.comap W'.ι).sections ⊤).map i.appTop.hom ≤ (I.comap D.ι).sections ⊤ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have := (I.comap W'.ι).app_mem_sections_comap i ha
      rwa [hcomap] at this
    have h₀ := Ideal.pow_right_mono hle n
    rw [← Ideal.map_pow] at h₀
    have h₂ := h₀ (Ideal.mem_map_of_mem i.appTop.hom h)
    rw [← hi, Scheme.Hom.comp_appTop]
    rwa [← hi] at h₂
  have : IsAffine D.toScheme := hD
  have h₂ : D.ι.appTop b ∈ (((I.ideal ⟨D.ι ''ᵁ ⊤,
        (isAffineOpen_top D.toScheme).image_of_isOpenImmersion D.ι⟩)).comap
      (D.ι.appIso ⊤).inv.hom) ^ n := by
    have e := I.ideal_comap_of_isOpenImmersion D.ι ⟨⊤, isAffineOpen_top D.toScheme⟩
    rw [← e, ← Scheme.IdealSheafData.sections_eq_ideal]
    exact h₁
  have h₃ : W.presheaf.map (homOfLE le_top : D ⟶ ⊤).op b ∈
      ((I.ideal ⟨⊤, isAffineOpen_top W⟩) ^ n).map
        (W.presheaf.map (homOfLE le_top : D ⟶ ⊤).op).hom := by
    rw [Ideal.map_pow]
    erw [I.map_ideal_basicOpen ⟨⊤, isAffineOpen_top W⟩ f]
    let V : W.affineOpens := ⟨D.ι ''ᵁ ⊤,
      (isAffineOpen_top D.toScheme).image_of_isOpenImmersion D.ι⟩
    let e := (D.ι.appIso ⊤).commRingCatIsoToRingEquiv
    have hc : (I.ideal V).comap (D.ι.appIso ⊤).inv.hom = (I.ideal V).map e :=
      Ideal.comap_symm e
    have h₄ : e.symm (D.ι.appTop b) ∈ (I.ideal V) ^ n := by
      have h₅ := h₂
      change _ ∈ ((I.ideal V).comap (D.ι.appIso ⊤).inv.hom) ^ n at h₅
      rw [hc, ← Ideal.map_pow] at h₅
      have h₆ : D.ι.appTop b ∈ ((I.ideal V) ^ n).comap e.symm := by
        rwa [Ideal.comap_symm e]
      exact h₆
    have h₇ : e.symm (D.ι.appTop b) = W.presheaf.map (homOfLE le_top : V.1 ⟶ ⊤).op b :=
      congr($(D.ι.app_appIso_inv ⊤) b)
    rw [h₇] at h₄
    have key : ∀ (V' : W.affineOpens) (_ : V'.1 = D),
        W.presheaf.map (homOfLE le_top : V'.1 ⟶ ⊤).op b ∈ (I.ideal V') ^ n →
          W.presheaf.map (homOfLE le_top : D ⟶ ⊤).op b ∈
            (I.ideal (W.affineBasicOpen (U := ⟨⊤, isAffineOpen_top W⟩) f)) ^ n := by
      intro V' hV'
      have : V' = W.affineBasicOpen (U := ⟨⊤, isAffineOpen_top W⟩) f := Subtype.ext hV'
      subst this
      exact id
    exact key V D.ι_image_top h₄
  let _ : Algebra Γ(W, ⊤) Γ(W, D) := (W.presheaf.map (homOfLE le_top : D ⟶ ⊤).op).hom.toAlgebra
  have : IsLocalization.Away f Γ(W, D) :=
    (isAffineOpen_top W).isLocalization_of_eq_basicOpen f (homOfLE le_top) rfl
  obtain ⟨⟨x, m⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)
    Γ(W, D)).1 h₃
  change algebraMap Γ(W, ⊤) Γ(W, D) b * algebraMap Γ(W, ⊤) Γ(W, D) m =
    algebraMap Γ(W, ⊤) Γ(W, D) x at hx
  rw [← map_mul] at hx
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(W, D)).1 hx
  obtain ⟨k, hk⟩ := c.2
  obtain ⟨l, hl⟩ := m.2
  refine ⟨k + l, ?_⟩
  have : f ^ (k + l) * b = c * x := by
    rw [← hc, ← hk, ← hl]
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ x.2

end HodgeAtoms
