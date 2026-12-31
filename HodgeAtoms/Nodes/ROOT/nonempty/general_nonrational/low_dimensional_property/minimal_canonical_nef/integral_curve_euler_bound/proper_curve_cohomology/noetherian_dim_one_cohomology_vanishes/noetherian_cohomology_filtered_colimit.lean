module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.godement_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.noetherian_sections_filtered_colimit
public import Other.AlgebraicTopology.Sheaf.FlasqueGlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child1
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Topology.NoetherianSpace
public import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
Sheaf cohomology on a Noetherian space commutes with filtered colimits (Hartshorne III.2.9).

The proof follows Hartshorne: take the Godement resolutions `C(F_a)` of the system, let `L` be
their colimit, check that `L` is a flasque resolution of `colim F_a` (filtered colimits of sheaves
are exact, and flasqueness passes to the colimit because sections over any open commute with the
colimit on a Noetherian space), compute cohomology by the acyclic resolutions, and finish with the
facts that global sections commute with the colimit and that homology of complexes of abelian
groups commutes with filtered colimits.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

/--
Let `T` be a Noetherian topological space, `F : J ⥤ Sheaf AddCommGrpCat T` a directed (filtered)
system of sheaves of abelian groups on `T`, and `c` a colimit cocone of `F` in abelian sheaves (so
`c.pt = colim_a F_a`). Then for every `p ≥ 0`, applying sheaf cohomology `H^p(T, -)` (Mathlib's
`Sheaf.functorH`, the `p`-th right derived functor of global sections) to `c` gives a colimit cocone
of abelian groups: the natural map `colim_a H^p(T, F_a) → H^p(T, colim_a F_a)` is an isomorphism.
-/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit"]
theorem noetherian_cohomology_filtered_colimit (T : TopCat.{u}) [NoetherianSpace T]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T) (c : Cocone F) (hc : IsColimit c) (p : ℕ) :
    Nonempty (IsColimit
      ((CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology T) p).mapCocone c)) := by
  -- homology of short complexes of abelian groups commutes with filtered colimits
  have hA : ∀ (Φ : J ⥤ ShortComplex AddCommGrpCat.{u}) (t : Cocone Φ),
      IsColimit (ShortComplex.π₁.mapCocone t) → IsColimit (ShortComplex.π₂.mapCocone t) →
      IsColimit (ShortComplex.π₃.mapCocone t) →
      Nonempty (IsColimit ((ShortComplex.homologyFunctor AddCommGrpCat.{u}).mapCocone t)) := by
    intro Φ t h₁ h₂ h₃
    have t₁ := isColimitOfPreserves (forget AddCommGrpCat.{u}) h₁
    have t₂ := isColimitOfPreserves (forget AddCommGrpCat.{u}) h₂
    have t₃ := isColimitOfPreserves (forget AddCommGrpCat.{u}) h₃
    -- elementwise facts about homology of short complexes of abelian groups
    have hπ : ∀ (S : ShortComplex AddCommGrpCat.{u}) (y : S.homology), ∃ z, S.homologyπ z = y :=
      fun S => (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
    have hi : ∀ (S : ShortComplex AddCommGrpCat.{u}), Function.Injective S.iCycles :=
      fun S => (AddCommGrpCat.mono_iff_injective _).1 inferInstance
    have hcyc : ∀ (S : ShortComplex AddCommGrpCat.{u}) (x : S.X₂), S.g x = 0 →
        ∃ z, S.iCycles z = x := fun S x hx =>
      ⟨S.abCyclesIso.inv ⟨x, hx⟩, S.abCyclesIso_inv_apply_iCycles ⟨x, hx⟩⟩
    have hbd : ∀ (S : ShortComplex AddCommGrpCat.{u}) (z : S.cycles), S.homologyπ z = 0 →
        ∃ w, S.toCycles w = z := fun S z hz => by
      have hex := (ShortComplex.mk _ _ S.toCycles_comp_homologyπ).exact_of_g_is_cokernel
        S.homologyIsCokernel
      exact (ShortComplex.ab_exact_iff _).1 hex z hz
    have : ReflectsColimitsOfShape J (forget AddCommGrpCat.{u}) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    refine ⟨isColimitOfReflects (forget AddCommGrpCat.{u}) ?_⟩
    refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
    · intro y
      obtain ⟨z, rfl⟩ := hπ _ y
      obtain ⟨j, (xj : (Φ.obj j).X₂), hxj⟩ :=
        Types.jointly_surjective_of_isColimit t₂ (t.pt.iCycles z)
      change (t.ι.app j).τ₂ xj = t.pt.iCycles z at hxj
      have h0 : (t.ι.app j).τ₃ ((Φ.obj j).g xj) = (t.ι.app j).τ₃ 0 := by
        rw [map_zero, ← ConcreteCategory.comp_apply, ← (t.ι.app j).comm₂₃,
          ConcreteCategory.comp_apply]
        change t.pt.g ((t.ι.app j).τ₂ xj) = 0
        rw [hxj, ← ConcreteCategory.comp_apply, ShortComplex.iCycles_g]
        rfl
      obtain ⟨k, f, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff' t₃ _ _).1 h0
      have hgk : (Φ.obj k).g ((Φ.map f).τ₂ xj) = 0 := by
        rw [← ConcreteCategory.comp_apply, (Φ.map f).comm₂₃, ConcreteCategory.comp_apply]
        exact hk.trans (map_zero (Φ.map f).τ₃.hom)
      obtain ⟨zk, hzk⟩ := hcyc _ _ hgk
      refine ⟨k, (Φ.obj k).homologyπ zk, ?_⟩
      change _ = ShortComplex.homologyMap (t.ι.app k) ((Φ.obj k).homologyπ zk)
      rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
        ConcreteCategory.comp_apply]
      congr 1
      apply hi
      have e1 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i (t.ι.app k)) zk
      have e2 := ConcreteCategory.congr_hom (congrArg ShortComplex.Hom.τ₂ (t.w f)) xj
      simp only [ConcreteCategory.comp_apply, ShortComplex.comp_τ₂] at e1 e2
      rw [← hxj, ← e2, ← hzk]
      exact e1.symm
    · intro i (a : (Φ.obj i).homology) (b : (Φ.obj i).homology) hab
      change ShortComplex.homologyMap (t.ι.app i) a = ShortComplex.homologyMap (t.ι.app i) b at hab
      have hd : ShortComplex.homologyMap (t.ι.app i) (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      obtain ⟨z, hz⟩ := hπ _ (a - b)
      have n1 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality (t.ι.app i)) z
      simp only [ConcreteCategory.comp_apply] at n1
      have h1 : t.pt.homologyπ (ShortComplex.cyclesMap (t.ι.app i) z) = 0 := by
        refine n1.symm.trans ?_
        rw [hz]
        exact hd
      obtain ⟨w, hw⟩ := hbd _ _ h1
      obtain ⟨j, (wj : (Φ.obj j).X₁), hwj⟩ := Types.jointly_surjective_of_isColimit t₁ w
      change (t.ι.app j).τ₁ wj = w at hwj
      have key : (t.ι.app j).τ₂ ((Φ.obj j).f wj) = (t.ι.app i).τ₂ ((Φ.obj i).iCycles z) := by
        have c1 := ConcreteCategory.congr_hom (t.ι.app j).comm₁₂ wj
        have c2 := ConcreteCategory.congr_hom t.pt.toCycles_i w
        have c3 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i (t.ι.app i)) z
        simp only [ConcreteCategory.comp_apply] at c1 c2 c3
        rw [← c1]
        refine (congrArg _ hwj).trans ?_
        refine c2.symm.trans ?_
        refine (congrArg _ hw).trans ?_
        exact c3
      obtain ⟨k, α, β, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ t₂).1 key
      refine ⟨k, β, ?_⟩
      change ShortComplex.homologyMap (Φ.map β) a = ShortComplex.homologyMap (Φ.map β) b
      rw [← sub_eq_zero, ← map_sub, ← hz]
      have n2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality (Φ.map β)) z
      simp only [ConcreteCategory.comp_apply] at n2
      rw [n2]
      have hc : ShortComplex.cyclesMap (Φ.map β) z = (Φ.obj k).toCycles ((Φ.map α).τ₁ wj) := by
        apply hi
        have c1 := ConcreteCategory.congr_hom (Φ.map α).comm₁₂ wj
        have c2 := ConcreteCategory.congr_hom (Φ.obj k).toCycles_i ((Φ.map α).τ₁ wj)
        have c3 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i (Φ.map β)) z
        simp only [ConcreteCategory.comp_apply] at c1 c2 c3
        rw [c3, c2, c1]
        exact hk.symm
      rw [hc]
      have := ConcreteCategory.congr_hom (Φ.obj k).toCycles_comp_homologyπ ((Φ.map α).τ₁ wj)
      simp only [ConcreteCategory.comp_apply] at this
      exact this.trans rfl
  -- a filtered colimit of flasque sheaves is flasque
  have hflasque : ∀ (D : J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T) (s : Cocone D), IsColimit s →
      (∀ j, (D.obj j).IsFlasque) → s.pt.IsFlasque := by
    intro D s hs hD
    refine ⟨fun {U V} i => ?_⟩
    obtain ⟨hV⟩ := noetherian_sections_filtered_colimit T D s hs V.unop
    let φ : D ⋙ (TopCat.Sheaf.forget AddCommGrpCat T ⋙ (evaluation _ _).obj U) ⟶
        D ⋙ (TopCat.Sheaf.forget AddCommGrpCat T ⋙ (evaluation _ _).obj V) :=
      { app := fun j => (D.obj j).obj.map i
        naturality := fun j k f => ((D.map f).hom.naturality i).symm }
    have : ∀ j, Epi (φ.app j) := fun j => (hD j).epi i
    exact colim.map_epi' φ
      ((TopCat.Sheaf.forget AddCommGrpCat T ⋙ (evaluation _ _).obj U).mapCocone s) hV
      (s.pt.obj.map i) (fun j => ((s.ι.app j).hom.naturality i).symm)
  -- a short complex of functors that is exact at every object is exact
  have hptEx : ∀ (S : ShortComplex (J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T)),
      (∀ j, (S.map ((evaluation J _).obj j)).Exact) → S.Exact := by
    intro S hS
    rw [ShortComplex.exact_iff_isZero_homology]
    exact Functor.isZero _ (fun j => IsZero.of_iso
      ((ShortComplex.exact_iff_isZero_homology _).1 (hS j))
      (S.mapHomologyIso ((evaluation J _).obj j)).symm)
  -- the Godement resolutions of the system and their colimit `L`
  obtain ⟨C, e, hd, hmono, hex0, hexS, hfl⟩ := godement_resolution T
  let K : J ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} T) ℕ := F ⋙ C
  obtain ⟨s, ⟨hs⟩⟩ : ∃ s : Cocone K, Nonempty (IsColimit s) := ⟨_, ⟨colimit.isColimit K⟩⟩
  have : ∀ n, HasColimit (K ⋙ HomologicalComplex.eval _ (ComplexShape.up ℕ) n) :=
    fun n => inferInstance
  have hsn : ∀ n, IsColimit ((HomologicalComplex.eval _ _ n).mapCocone s) :=
    fun n => isColimitOfPreserves _ hs
  have he : ∀ {j k : J} (f : j ⟶ k),
      F.map f ≫ e.app (F.obj k) = e.app (F.obj j) ≫ (C.map (F.map f)).f 0 :=
    fun f => e.naturality (F.map f)
  let eG : c.pt ⟶ s.pt.X 0 := hc.desc
    { pt := s.pt.X 0
      ι :=
        { app := fun j => e.app (F.obj j) ≫ (s.ι.app j).f 0
          naturality := fun j k f => by
            have h2 := HomologicalComplex.congr_hom (s.w f) 0
            dsimp at h2 ⊢
            rw [Category.comp_id, reassoc_of% (he f)]
            exact congrArg (fun g => e.app (F.obj j) ≫ g) h2 } }
  have heG : ∀ j, c.ι.app j ≫ eG = e.app (F.obj j) ≫ (s.ι.app j).f 0 := fun j => hc.fac _ j
  have hcm : ∀ j (a b : ℕ),
      (s.ι.app j).f a ≫ s.pt.d a b = (K.obj j).d a b ≫ (s.ι.app j).f b :=
    fun j a b => (s.ι.app j).comm a b
  have comp_dG : eG ≫ s.pt.d 0 1 = 0 := hc.hom_ext (fun j => by
    rw [reassoc_of% (heG j), hcm, ← Category.assoc, show e.app (F.obj j) ≫ (K.obj j).d 0 1 = 0
      from hd _, zero_comp, comp_zero])
  have mono_eG : Mono eG := by
    let φ : F ⟶ K ⋙ HomologicalComplex.eval _ _ 0 := Functor.whiskerLeft F e
    have : ∀ j, Mono (φ.app j) := fun j => hmono _
    have := NatTrans.mono_of_mono_app φ
    exact colim.map_mono' φ hc (hsn 0) eG heG
  have ex0 : (ShortComplex.mk eG (s.pt.d 0 1) comp_dG).Exact := by
    let S : ShortComplex (J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T) :=
      ShortComplex.mk (Functor.whiskerLeft F e : F ⟶ K ⋙ HomologicalComplex.eval _ _ 0)
        (Functor.whiskerLeft K (HomologicalComplex.dNatTrans _ _ 0 1))
        (NatTrans.ext (funext fun j => hd _))
    have hS : S.Exact := hptEx S (fun j => hex0 (F.obj j))
    exact colim.exact_mapShortComplex hS hc (hsn 0) (hsn 1) eG (s.pt.d 0 1) heG
      (fun j => hcm j 0 1)
  have exS : ∀ n : ℕ, s.pt.ExactAt (n + 1) := fun n => by
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    let S : ShortComplex (J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T) :=
      ShortComplex.mk (Functor.whiskerLeft K (HomologicalComplex.dNatTrans _ _ n (n + 1)))
        (Functor.whiskerLeft K (HomologicalComplex.dNatTrans _ _ (n + 1) (n + 2)))
        (by ext j; simp)
    have hS : S.Exact := hptEx S (fun j => by
      have := hexS (F.obj j) n
      rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)] at this
      exact this)
    exact colim.exact_mapShortComplex hS (hsn n) (hsn (n + 1)) (hsn (n + 2))
      (s.pt.d n (n + 1)) (s.pt.d (n + 1) (n + 2)) (fun j => hcm j _ _) (fun j => hcm j _ _)
  -- acyclic resolutions of the `F j` and of the colimit
  have hacR : ∀ j (i k : ℕ),
      Subsingleton (CategoryTheory.Sheaf.H.{u} ((C.obj (F.obj j)).X i) (k + 1)) :=
    fun j i k => by
      have := hfl (F.obj j) i
      exact TopCat.Sheaf.IsFlasque.subsingleton_cohomology_succ _ k
  have hacG : ∀ (i k : ℕ), Subsingleton (CategoryTheory.Sheaf.H.{u} (s.pt.X i) (k + 1)) :=
    fun i k => by
      have : (s.pt.X i).IsFlasque :=
        hflasque (K ⋙ HomologicalComplex.eval _ _ i) _ (hsn i) (fun j => hfl (F.obj j) i)
      exact TopCat.Sheaf.IsFlasque.subsingleton_cohomology_succ (s.pt.X i) k
  let _ : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} T) (q : ℕ),
      AddCommGroup (CategoryTheory.Sheaf.H.{u} G q) := fun _ _ => Abelian.Ext.instAddCommGroup
  choose cmp hcmp using acyclic_resolution_computes_ext_cohomology T
  -- global sections of the colimit resolution
  let Γc := (Sheaf.Γ (Opens.grothendieckTopology T) AddCommGrpCat.{u}).mapHomologicalComplex
    (ComplexShape.up ℕ)
  have hΓ : ∀ n, IsColimit ((Γc ⋙ HomologicalComplex.eval _ _ n).mapCocone s) := fun n =>
    IsColimit.mapCoconeEquiv
      (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology T) AddCommGrpCat.{u}
        isTerminalTop).symm
      (noetherian_sections_filtered_colimit T (K ⋙ HomologicalComplex.eval _ _ n) _
        (hsn n) ⊤).some
  obtain ⟨hH⟩ := hA (K ⋙ Γc ⋙ HomologicalComplex.shortComplexFunctor _ _ p)
    ((Γc ⋙ HomologicalComplex.shortComplexFunctor _ _ p).mapCocone s) (hΓ _) (hΓ _) (hΓ _)
  let Q := (Γc ⋙ HomologicalComplex.homologyFunctor _ _ p).mapCocone s
  have hQ : IsColimit Q := hH
  -- transport along the comparison bijections `H^p(T, -) ≃ H^p(Γ(T, resolution))`, on
  -- underlying types (the forgetful functor reflects filtered colimits)
  have hQT := isColimitOfPreserves (forget AddCommGrpCat.{u}) hQ
  let θ : (F ⋙ CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology T) p) ⋙
      forget AddCommGrpCat.{u} ≅
      (K ⋙ Γc ⋙ HomologicalComplex.homologyFunctor _ _ p) ⋙ forget AddCommGrpCat.{u} :=
    NatIso.ofComponents
      (fun j => (cmp (F.obj j) (C.obj (F.obj j)) (e.app (F.obj j)) (hd _) (hex0 _) (hexS _)
        (hacR j) p).toEquiv.toIso) (fun {j k} f => by
      ext x
      exact (hcmp (F.obj j) (C.obj (F.obj j)) (e.app (F.obj j)) (hd _) (hex0 _) (hexS _) (hacR j)
        (F.obj k) (C.obj (F.obj k)) (e.app (F.obj k)) (hd _) (hex0 _) (hexS _) (hacR k)
        (F.map f) (C.map (F.map f)) (he f).symm p x).symm)
  let ψ : (forget AddCommGrpCat.{u}).obj
      ((CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology T) p).obj c.pt) ≅
      (forget AddCommGrpCat.{u}).obj Q.pt :=
    (cmp c.pt s.pt eG comp_dG ex0 exS hacG p).toEquiv.toIso
  have : ReflectsColimitsOfShape J (forget AddCommGrpCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget AddCommGrpCat.{u})
    (IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv θ _).symm hQT)
      (Cocone.ext ψ.symm (fun j => ?_)))⟩
  ext x
  refine (cmp c.pt s.pt eG comp_dG ex0 exS hacG p).toEquiv.symm_apply_eq.2 ?_
  exact hcmp (F.obj j) (C.obj (F.obj j)) (e.app (F.obj j)) (hd _) (hex0 _) (hexS _) (hacR j)
    c.pt s.pt eG comp_dG ex0 exS hacG (c.ι.app j) (s.ι.app j) (heG j).symm p x
