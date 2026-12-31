module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialFormsComp
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.RestrictionArrowsDerealization
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

section PullbackCoherence

@[reassoc]
private lemma pullbackComp_inv_app_comp_pullbackCongr_first
    {X Y Z : Scheme.{u}} {a b : X ⟶ Y} (p : a = b) (f : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp a f).inv.app M ≫
      (Scheme.Modules.pullbackCongr p).hom.app ((Scheme.Modules.pullback f).obj M) =
    eqToHom (by rw [p]) ≫ (Scheme.Modules.pullbackComp b f).inv.app M := by
  cases p
  simp [Scheme.Modules.pullbackCongr]

@[reassoc]
private lemma pullbackComp_inv_app_comp_pullback_map
    {W X Y : Scheme.{u}} (k : W ⟶ X) (f : X ⟶ Y)
    {M N : Y.Modules} (t : M ⟶ N) :
    (Scheme.Modules.pullbackComp k f).inv.app M ≫
      (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback f).map t) =
    (Scheme.Modules.pullback (k ≫ f)).map t ≫
      (Scheme.Modules.pullbackComp k f).inv.app N :=
  ((Scheme.Modules.pullbackComp k f).inv.naturality t).symm

@[reassoc]
private lemma pullbackCongr_hom_app_naturality
    {X Y : Scheme.{u}} {a b : X ⟶ Y} (p : a = b)
    {M N : Y.Modules} (t : M ⟶ N) :
    (Scheme.Modules.pullbackCongr p).hom.app M ≫ (Scheme.Modules.pullback b).map t =
      (Scheme.Modules.pullback a).map t ≫ (Scheme.Modules.pullbackCongr p).hom.app N := by
  cases p
  simp [Scheme.Modules.pullbackCongr]

private lemma eqToHom_congr {C : Type*} [Category C] {a b : C} (h h' : a = b) :
    eqToHom h = eqToHom h' := by
  rw [Subsingleton.elim h h']

private lemma eqToHom_symm_comp {C : Type*} [Category C] {a b : C} (h : a = b) :
    (eqToHom h.symm : b ⟶ a) ≫ eqToHom h = 𝟙 b := by
  rw [eqToHom_trans, eqToHom_congr _ rfl, eqToHom_refl]

end PullbackCoherence

/-- The canonical map of relative cotangent sheaves attached to a square of schemes. -/
@[no_expose]
noncomputable def gwCotangentPullbackMap
    {U M U' M' : Scheme.{u}}
    (φ : U' ⟶ U) (π : U ⟶ M) (π' : U' ⟶ M') (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) :
    (Scheme.Modules.pullback φ).obj (gwCotangentΩ π) ⟶ gwCotangentΩ π' :=
  (Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
    _root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
      ofRelativeDifferentials π'

theorem gwCotangentPullbackMap_comp
    {U1 M1 U2 M2 U3 M3 : Scheme.{u}}
    (φ21 : U2 ⟶ U1) (π1 : U1 ⟶ M1) (π2 : U2 ⟶ M2) (g21 : M2 ⟶ M1)
    (hπ21 : φ21 ≫ π1 = π2 ≫ g21)
    (φ32 : U3 ⟶ U2) (π3 : U3 ⟶ M3) (g32 : M3 ⟶ M2)
    (hπ32 : φ32 ≫ π2 = π3 ≫ g32)
    (hπ : (φ32 ≫ φ21) ≫ π1 = π3 ≫ (g32 ≫ g21)) :
    gwCotangentPullbackMap (φ32 ≫ φ21) π1 π3 (g32 ≫ g21) hπ =
      (Scheme.Modules.pullbackComp φ32 φ21).inv.app (gwCotangentΩ π1) ≫
        (Scheme.Modules.pullback φ32).map
          (gwCotangentPullbackMap φ21 π1 π2 g21 hπ21) ≫
        gwCotangentPullbackMap φ32 π2 π3 g32 hπ32 := by
  unfold gwCotangentPullbackMap
  rw [_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_pullbackComp
    φ21 φ32 π1 π2 π3 g21 g32 (g32 ≫ g21) hπ21 hπ32 hπ]
  simp only [Functor.map_comp, Category.assoc]
  have hcancel : ofRelativeDifferentials π2 ≫ gwToRelativeDifferentials π2 = 𝟙 _ :=
    ofRelativeDifferentials_comp_gwToRelativeDifferentials π2
  have hmap_assoc : ∀ {X : U3.Modules}
      (q : (Scheme.Modules.pullback φ32).obj
        (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π2) ⟶ X),
      (Scheme.Modules.pullback φ32).map (ofRelativeDifferentials π2) ≫
        ((Scheme.Modules.pullback φ32).map (gwToRelativeDifferentials π2) ≫ q) = q := by
    intro X q
    rw [← Category.assoc, ← Functor.map_comp, hcancel]
    simp
  simp only [hmap_assoc]
  rw [← Category.assoc]
  rw [((Scheme.Modules.pullbackComp φ32 φ21).inv.naturality
      (gwToRelativeDifferentials π1))]
  simp only [Category.assoc]
  rfl

theorem schemeSectionCotangentPullback_eq_relativeDifferentials'
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U) (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) (hσ : σ' ≫ φ = f ≫ σ) :
    schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ =
      (Scheme.Modules.pullback f).map
          (eqToHom (gwMarkedSectionCotangentLine_eq_pullback π σ)) ≫
        (Scheme.Modules.pullbackComp f σ).hom.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullbackCongr hσ.symm).hom.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullbackComp σ' φ).inv.app (gwCotangentΩ π) ≫
        (Scheme.Modules.pullback σ').map (gwCotangentPullbackMap φ π π' g hπ) ≫
        eqToHom (gwMarkedSectionCotangentLine_eq_pullback π' σ').symm := by
  rw [schemeSectionCotangentPullback_eq_relativeDifferentials]
  rfl

theorem schemeSectionCotangentPullback_comp
    {S1 U1 M1 S2 U2 M2 S3 U3 M3 : Scheme.{u}}
    (π1 : U1 ⟶ M1) (σ1 : S1 ⟶ U1)
    (π2 : U2 ⟶ M2) (σ2 : S2 ⟶ U2)
    (π3 : U3 ⟶ M3) (σ3 : S3 ⟶ U3)
    (f21 : S2 ⟶ S1) (φ21 : U2 ⟶ U1) (g21 : M2 ⟶ M1)
    (hπ21 : φ21 ≫ π1 = π2 ≫ g21) (hσ21 : σ2 ≫ φ21 = f21 ≫ σ1)
    (f32 : S3 ⟶ S2) (φ32 : U3 ⟶ U2) (g32 : M3 ⟶ M2)
    (hπ32 : φ32 ≫ π2 = π3 ≫ g32) (hσ32 : σ3 ≫ φ32 = f32 ≫ σ2)
    (hπ : (φ32 ≫ φ21) ≫ π1 = π3 ≫ (g32 ≫ g21))
    (hσ : σ3 ≫ (φ32 ≫ φ21) = (f32 ≫ f21) ≫ σ1) :
    schemeSectionCotangentPullback π1 σ1 π3 σ3 (f32 ≫ f21) (φ32 ≫ φ21)
        (g32 ≫ g21) hπ hσ =
      (Scheme.Modules.pullbackComp f32 f21).inv.app
          (gwMarkedSectionCotangentLine π1 σ1) ≫
        (Scheme.Modules.pullback f32).map
          (schemeSectionCotangentPullback π1 σ1 π2 σ2 f21 φ21 g21 hπ21 hσ21) ≫
        schemeSectionCotangentPullback π2 σ2 π3 σ3 f32 φ32 g32 hπ32 hσ32 := by
  simp only [schemeSectionCotangentPullback_eq_relativeDifferentials',
    Functor.map_comp, Category.assoc]
  -- Replace the left-hand middle map using the cocycle of `gwCotangentPullbackMap`.
  rw [gwCotangentPullbackMap_comp φ21 π1 π2 g21 hπ21 φ32 π3 g32 hπ32 hπ]
  simp only [Functor.map_comp, Category.assoc]
  -- Normalize the right-hand pullback coherence.
  rw [pullbackComp_inv_app_comp_pullback_map_assoc (k := f32) (f := f21)
    (M := gwMarkedSectionCotangentLine π1 σ1)
    (N := (Scheme.Modules.pullback σ1).obj (gwCotangentΩ π1))
    (t := eqToHom (gwMarkedSectionCotangentLine_eq_pullback π1 σ1))]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc
    (f := f32) (g := f21) (h := σ1)
    (M := gwCotangentΩ π1)]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc
    (f := f32) (a := f21 ≫ σ1) (b := σ2 ≫ φ21) (p := hσ21.symm)
    (M := gwCotangentΩ π1)]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc
    (f := f32) (g := σ2) (h := φ21)
    (M := gwCotangentΩ π1)]
  rw [pullbackComp_inv_app_comp_pullback_map_assoc (k := f32) (f := σ2)
    (M := (Scheme.Modules.pullback φ21).obj (gwCotangentΩ π1))
    (N := gwCotangentΩ π2)
    (t := gwCotangentPullbackMap φ21 π1 π2 g21 hπ21)]
  -- Cancel the pullback identity bookkeeping and the two pullback compositions.
  have hid_assoc : ∀ {X : S3.Modules}
      (q : (Scheme.Modules.pullback f32).obj
        ((Scheme.Modules.pullback σ2).obj (gwCotangentΩ π2)) ⟶ X),
      (Scheme.Modules.pullback f32).map
          (eqToHom (gwMarkedSectionCotangentLine_eq_pullback π2 σ2).symm) ≫
        ((Scheme.Modules.pullback f32).map
          (eqToHom (gwMarkedSectionCotangentLine_eq_pullback π2 σ2)) ≫ q) = q := by
    intro X q
    rw [← Category.assoc, ← Functor.map_comp]
    have h1 : (eqToHom (gwMarkedSectionCotangentLine_eq_pullback π2 σ2).symm :
        (Scheme.Modules.pullback σ2).obj (gwCotangentΩ π2) ⟶
          gwMarkedSectionCotangentLine π2 σ2) ≫
        eqToHom (gwMarkedSectionCotangentLine_eq_pullback π2 σ2) = 𝟙 _ :=
      eqToHom_symm_comp _
    rw [h1]
    simp
  have hinvhom_assoc : ∀ {X : S3.Modules}
      (q : (Scheme.Modules.pullback (f32 ≫ σ2)).obj (gwCotangentΩ π2) ⟶ X),
      (Scheme.Modules.pullbackComp f32 σ2).inv.app (gwCotangentΩ π2) ≫
        ((Scheme.Modules.pullbackComp f32 σ2).hom.app (gwCotangentΩ π2) ≫ q) = q := by
    intro X q
    rw [← Category.assoc, (Scheme.Modules.pullbackComp f32 σ2).inv_hom_id_app]
    simp
  simp only [hid_assoc, hinvhom_assoc]
  -- Move the congruence across the middle map and match the outer square.
  rw [← pullbackCongr_hom_app_naturality_assoc (p := hσ32.symm)
    (t := gwCotangentPullbackMap φ21 π1 π2 g21 hπ21)]
  rw [pullbackComp_inv_app_comp_pullbackCongr_first_assoc (p := hσ32.symm)
    (f := φ21) (M := gwCotangentΩ π1)]
  -- Expand the left-hand pulled-back map in the other order.
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc
    (f := σ3) (g := φ32) (h := φ21) (M := gwCotangentΩ π1)]
  rw [pullbackComp_inv_app_comp_pullback_map_assoc (k := σ3) (f := φ32)
    (M := (Scheme.Modules.pullback φ21).obj (gwCotangentΩ π1))
    (N := gwCotangentΩ π2)
    (t := gwCotangentPullbackMap φ21 π1 π2 g21 hπ21)]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]



theorem gwCotangentPullbackMap_congr
    {U M U' M' : Scheme.{u}}
    (φ : U' ⟶ U) (π : U ⟶ M) (π' : U' ⟶ M') (g : M' ⟶ M)
    (hπ hπ' : φ ≫ π = π' ≫ g) :
    gwCotangentPullbackMap φ π π' g hπ = gwCotangentPullbackMap φ π π' g hπ' := by
  unfold gwCotangentPullbackMap
  rw [_root_.Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_eq_of_comm
    g g hπ hπ']

theorem schemeSectionCotangentPullback_congr_proofs
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U) (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ hπ' : φ ≫ π = π' ≫ g) (hσ hσ' : σ' ≫ φ = f ≫ σ) :
    schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ =
      schemeSectionCotangentPullback π σ π' σ' f φ g hπ' hσ' := by
  simp only [schemeSectionCotangentPullback_eq_relativeDifferentials']

theorem schemeSectionCotangentPullback_congr_maps
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U) (π' : U' ⟶ M') (σ' : S' ⟶ U')
    {f f' : S' ⟶ S} (hf : f = f') {φ φ' : U' ⟶ U} (hφ : φ = φ')
    {g g' : M' ⟶ M} (hg : g = g')
    (hπ : φ ≫ π = π' ≫ g) (hπ' : φ' ≫ π = π' ≫ g')
    (hσ : σ' ≫ φ = f ≫ σ) (hσ' : σ' ≫ φ' = f' ≫ σ) :
    schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ =
      eqToHom (congrArg (fun k : S' ⟶ S =>
          (Scheme.Modules.pullback k).obj (gwMarkedSectionCotangentLine π σ)) hf) ≫
        schemeSectionCotangentPullback π σ π' σ' f' φ' g' hπ' hσ' := by
  cases hf
  cases hφ
  cases hg
  simp only [eqToHom_refl, Category.id_comp]
/-- The presheaf pullback of two representables is the representable of the scheme pullback,
through the limit preservation of the Yoneda embedding. -/
noncomputable def yonedaPullbackIsoGen {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    Limits.pullback (yoneda.map f) (yoneda.map g) ≅ yoneda.obj (Limits.pullback f g) :=
  (IsPullback.isoIsPullback _ _
    (IsPullback.map yoneda (IsPullback.of_hasPullback f g))
    (IsPullback.of_hasPullback (yoneda.map f) (yoneda.map g))).symm

@[simp]
theorem yonedaPullbackIsoGen_hom_fst {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    (yonedaPullbackIsoGen f g).hom ≫ yoneda.map (Limits.pullback.fst f g) =
      Limits.pullback.fst (yoneda.map f) (yoneda.map g) :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

@[simp]
theorem yonedaPullbackIsoGen_hom_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    (yonedaPullbackIsoGen f g).hom ≫ yoneda.map (Limits.pullback.snd f g) =
      Limits.pullback.snd (yoneda.map f) (yoneda.map g) :=
  IsPullback.isoIsPullback_inv_snd _ _ _ _

theorem yonedaPullbackIsoGen_inv_fst {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    (yonedaPullbackIsoGen f g).inv ≫ Limits.pullback.fst (yoneda.map f) (yoneda.map g) =
      yoneda.map (Limits.pullback.fst f g) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

theorem yonedaPullbackIsoGen_inv_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    (yonedaPullbackIsoGen f g).inv ≫ Limits.pullback.snd (yoneda.map f) (yoneda.map g) =
      yoneda.map (Limits.pullback.snd f g) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

section GeneralChartOverlap

variable {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n)
    (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))

/-- The outer square of the pasted pullback of the family along `g ≫ 𝒰.f i` is a pullback. -/
theorem chartOverlapOuter_isPullback (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    IsPullback
      (pullback.fst (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)))
      (pullback.snd (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g))
      F.space.hom.hom (yoneda.map g ≫ yoneda.map (𝒰.f i)) := by
  have s1 : IsPullback (pullback.fst (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g))
      (pullback.snd (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g))
      (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) :=
    IsPullback.of_hasPullback _ _
  have s2 : IsPullback (pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)))
      (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
      F.space.hom.hom (yoneda.map (𝒰.f i)) :=
    IsPullback.of_hasPullback _ _
  exact s1.paste_horiz s2

/-- The pasted pullback of the functor of points of the family along `g ≫ 𝒰.f i`, as an
isomorphism of the two pullbacks. -/
noncomputable def chartPastedIsoGen (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    pullback F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) ≅
      pullback (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) :=
  (chartOverlapOuter_isPullback F 𝒰 i g).isoIsPullback _ _
    (IsPullback.of_hasPullback F.space.hom.hom _) |>.symm

theorem chartPastedIsoGen_hom_snd (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    (chartPastedIsoGen F 𝒰 i g).hom ≫
      pullback.snd (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) =
      pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) :=
  IsPullback.isoIsPullback_inv_snd _ _ (chartOverlapOuter_isPullback F 𝒰 i g)
    (IsPullback.of_hasPullback F.space.hom.hom _)

theorem chartPastedIsoGen_hom_fst (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    (chartPastedIsoGen F 𝒰 i g).hom ≫
        pullback.fst (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
      pullback.fst F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) :=
  IsPullback.isoIsPullback_inv_fst _ _ (chartOverlapOuter_isPullback F 𝒰 i g)
    (IsPullback.of_hasPullback F.space.hom.hom _)

theorem chartPastedIsoGen_inv_fst (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    (chartPastedIsoGen F 𝒰 i g).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) =
      pullback.fst (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) :=
  IsPullback.isoIsPullback_hom_fst _ _ (chartOverlapOuter_isPullback F 𝒰 i g)
    (IsPullback.of_hasPullback F.space.hom.hom _)

theorem chartPastedIsoGen_inv_snd (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    (chartPastedIsoGen F 𝒰 i g).inv ≫ pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) =
      pullback.snd (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) :=
  IsPullback.isoIsPullback_hom_snd _ _ (chartOverlapOuter_isPullback F 𝒰 i g)
    (IsPullback.of_hasPullback F.space.hom.hom _)

/-- The functor of points of the total space of `P i`, base changed along `g`, is the
pullback of the family along `g ≫ 𝒰.f i`, identified via the chart isomorphism `e i`. -/
noncomputable def chartPresheafBaseChangeIsoGen (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    pullback F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) ≅
      yoneda.obj (Limits.pullback (P i).toBase g) :=
  chartPastedIsoGen F 𝒰 i g ≪≫
    Stacks.Groupoids.pullbackIsoOfIsoLeft (e i) (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
      (yoneda.map (P i).toBase) (yoneda.map g) (he i) ≪≫
    yonedaPullbackIsoGen (P i).toBase g

theorem pullbackIsoOfIsoLeft_inv_fst_gen {𝒞 : Type*} [CategoryTheory.Category.{u} 𝒞]
    {V W Y Z : 𝒞} (i : V ≅ W) (q : V ⟶ Y) (f : W ⟶ Y)
    (g : Z ⟶ Y) (hq : i.hom ≫ f = q) [Limits.HasPullback q g] [Limits.HasPullback f g] :
    (Stacks.Groupoids.pullbackIsoOfIsoLeft i q f g hq).inv ≫ Limits.pullback.fst q g =
      Limits.pullback.fst f g ≫ i.inv := by
  rw [← Stacks.Groupoids.pullbackIsoOfIsoLeft_hom_fst_comp_inv i q f g hq]
  simp only [Iso.inv_hom_id_assoc]

theorem pullbackIsoOfIsoLeft_inv_snd_gen {𝒞 : Type*} [CategoryTheory.Category.{u} 𝒞]
    {V W Y Z : 𝒞} (i : V ≅ W) (q : V ⟶ Y) (f : W ⟶ Y)
    (g : Z ⟶ Y) (hq : i.hom ≫ f = q) [Limits.HasPullback q g] [Limits.HasPullback f g] :
    (Stacks.Groupoids.pullbackIsoOfIsoLeft i q f g hq).inv ≫ Limits.pullback.snd q g =
      Limits.pullback.snd f g := by
  rw [← Stacks.Groupoids.pullbackIsoOfIsoLeft_hom_snd i q f g hq]
  exact Iso.inv_hom_id_assoc _ _

theorem chartPresheafBaseChangeIsoGen_hom_snd (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    (chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).hom ≫
      yoneda.map (Limits.pullback.snd (P i).toBase g) =
      pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) := by
  unfold chartPresheafBaseChangeIsoGen
  simp only [Iso.trans_hom, Category.assoc, yonedaPullbackIsoGen_hom_snd,
    Stacks.Groupoids.pullbackIsoOfIsoLeft_hom_snd, chartPastedIsoGen_hom_snd]

theorem chartPresheafBaseChangeIsoGen_inv_snd (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    (chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).inv ≫
        pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) =
      yoneda.map (Limits.pullback.snd (P i).toBase g) := by
  rw [← chartPresheafBaseChangeIsoGen_hom_snd F 𝒰 P e he i g]
  exact Iso.inv_hom_id_assoc _ _

theorem chartPresheafBaseChangeIsoGen_inv_fst (i : 𝒰.I₀) {W : Scheme.{u}} (g : W ⟶ 𝒰.X i) :
    (chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) =
      yoneda.map (Limits.pullback.fst (P i).toBase g) ≫ (e i).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) := by
  unfold chartPresheafBaseChangeIsoGen
  simp only [Iso.trans_inv, Category.assoc, chartPastedIsoGen_inv_fst]
  have h2 : (Stacks.Groupoids.pullbackIsoOfIsoLeft (e i)
        (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
        (yoneda.map (P i).toBase) (yoneda.map g) (he i)).inv ≫
        pullback.fst (pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map g) ≫
          pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
      pullback.fst (yoneda.map (P i).toBase) (yoneda.map g) ≫ (e i).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) := by
    rw [← Category.assoc,
      pullbackIsoOfIsoLeft_inv_fst_gen (e i) _ _ _ (he i), Category.assoc]
  have h3 : (yonedaPullbackIsoGen (P i).toBase g).inv ≫
        pullback.fst (yoneda.map (P i).toBase) (yoneda.map g) ≫
          ((e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) =
      yoneda.map (Limits.pullback.fst (P i).toBase g) ≫
        ((e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) := by
    rw [← Category.assoc, yonedaPullbackIsoGen_inv_fst]
  rw [h2]
  exact h3

/-- The transport isomorphism identifying the functor of points of the family over two
charts on the same test base via the overlap condition. -/
theorem chartOverlap_condition {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    yoneda.map (α ≫ 𝒰.f i) = yoneda.map (β ≫ 𝒰.f j) := by
  rw [hαβ]

noncomputable def overlapTransportGen {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    pullback F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≅
      pullback F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j)) :=
  pullback.congrHom rfl (chartOverlap_condition 𝒰 i j α β hαβ)

theorem overlapTransportGen_hom_fst {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    (overlapTransportGen F 𝒰 i j α β hαβ).hom ≫
        pullback.fst F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j)) =
      pullback.fst F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) := by
  have hcond := chartOverlap_condition 𝒰 i j α β hαβ
  have w : (pullback.fst F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫ 𝟙 F.space.left.obj) ≫
          F.space.hom.hom =
      (pullback.snd F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫
          𝟙 (yoneda.obj W)) ≫
          yoneda.map (β ≫ 𝒰.f j) := by
    simp only [Category.comp_id, Category.id_comp, Category.assoc]
    rw [← hcond]
    exact pullback.condition
  have h1 := pullback.lift_fst
    (pullback.fst F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫ 𝟙 F.space.left.obj)
    (pullback.snd F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫
        𝟙 (yoneda.obj W))
    w
  change pullback.lift _ _ w ≫ pullback.fst F.space.hom.hom _ =
    pullback.fst F.space.hom.hom _
  exact h1.trans (Category.comp_id _)

theorem overlapTransportGen_hom_snd {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    (overlapTransportGen F 𝒰 i j α β hαβ).hom ≫
        pullback.snd F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j)) =
      pullback.snd F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) := by
  have hcond := chartOverlap_condition 𝒰 i j α β hαβ
  have w : (pullback.fst F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫ 𝟙 F.space.left.obj) ≫
          F.space.hom.hom =
      (pullback.snd F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫
          𝟙 (yoneda.obj W)) ≫
          yoneda.map (β ≫ 𝒰.f j) := by
    simp only [Category.comp_id, Category.id_comp, Category.assoc]
    rw [← hcond]
    exact pullback.condition
  have h1 := pullback.lift_snd
    (pullback.fst F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫ 𝟙 F.space.left.obj)
    (pullback.snd F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) ≫
        𝟙 (yoneda.obj W))
    w
  change pullback.lift _ _ w ≫ pullback.snd F.space.hom.hom _ =
    pullback.snd F.space.hom.hom _
  exact h1.trans (Category.comp_id _)

/-- The functor of points of the total space of the pulled-back family over the two charts,
identified via the chart isomorphisms and the overlap condition. -/
noncomputable def overlapPresheafIsoGen {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    yoneda.obj (Limits.pullback (P i).toBase α) ≅
      yoneda.obj (Limits.pullback (P j).toBase β) :=
  (chartPresheafBaseChangeIsoGen F 𝒰 P e he i α).symm ≪≫
    overlapTransportGen F 𝒰 i j α β hαβ ≪≫
    chartPresheafBaseChangeIsoGen F 𝒰 P e he j β

theorem overlapPresheafIsoGen_hom {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    (overlapPresheafIsoGen F 𝒰 P e he i j α β hαβ).hom =
      (chartPresheafBaseChangeIsoGen F 𝒰 P e he i α).inv ≫
        (overlapTransportGen F 𝒰 i j α β hαβ).hom ≫
          (chartPresheafBaseChangeIsoGen F 𝒰 P e he j β).hom := by
  simp only [overlapPresheafIsoGen, Iso.trans_hom, Iso.symm_hom]

/-- The scheme-level overlap isomorphism between the total spaces of the two pulled-back
families. -/
noncomputable def schemeOverlapIsoGen {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    Limits.pullback (P i).toBase α ≅ Limits.pullback (P j).toBase β :=
  Yoneda.fullyFaithful.preimageIso (overlapPresheafIsoGen F 𝒰 P e he i j α β hαβ)

theorem schemeOverlapIsoGen_hom_snd {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom ≫
        Limits.pullback.snd (P j).toBase β =
      Limits.pullback.snd (P i).toBase α := by
  apply Yoneda.fullyFaithful.map_injective
  have hθ : yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom =
      (overlapPresheafIsoGen F 𝒰 P e he i j α β hαβ).hom := by
    unfold schemeOverlapIsoGen
    simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  rw [yoneda.map_comp, hθ, overlapPresheafIsoGen_hom]
  simp only [Category.assoc, chartPresheafBaseChangeIsoGen_hom_snd,
    overlapTransportGen_hom_snd, chartPresheafBaseChangeIsoGen_inv_snd]

theorem schemeOverlapIsoGen_inv_snd {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).inv ≫
        Limits.pullback.snd (P i).toBase α =
      Limits.pullback.snd (P j).toBase β := by
  have h := schemeOverlapIsoGen_hom_snd F 𝒰 P e he i j α β hαβ
  rw [← h]
  rw [Iso.inv_hom_id_assoc]

variable (hem : ∀ i (k : Fin n), yoneda.map ((P i).marking k) ≫ (e i).inv ≫
    pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
  yoneda.map (𝒰.f i) ≫ (F.marking k).hom)

theorem marking_hom_comp_hom_gen (k : Fin n) :
    (F.marking k).hom ≫ F.space.hom.hom = 𝟙 _ :=
  congrArg (fun f => f.hom) (F.marking_comp_hom k)

/-- The map from the functor of points of the base into the pullback of the family, induced by
the `mm`th marking of the family. -/
noncomputable def markingPresheafHomGen (mm : Fin n) (i : 𝒰.I₀) {W : Scheme.{u}}
    (g : W ⟶ 𝒰.X i) :
    yoneda.obj W ⟶ pullback F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) :=
  pullback.lift (yoneda.map (g ≫ 𝒰.f i) ≫ (F.marking mm).hom) (𝟙 _) (by
    have h1 : (F.marking mm).hom ≫ F.space.hom.hom = 𝟙 _ := marking_hom_comp_hom_gen F mm
    exact (Category.assoc _ _ _).trans
      (((congrArg (fun x => yoneda.map (g ≫ 𝒰.f i) ≫ x) h1).trans
        (Category.comp_id _)).trans (Category.id_comp _).symm))

theorem markingPresheafHomGen_hom_snd (mm : Fin n) (i : 𝒰.I₀) {W : Scheme.{u}}
    (g : W ⟶ 𝒰.X i) :
    markingPresheafHomGen F 𝒰 mm i g ≫
      pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem markingPresheafHomGen_hom_fst (mm : Fin n) (i : 𝒰.I₀) {W : Scheme.{u}}
    (g : W ⟶ 𝒰.X i) :
    markingPresheafHomGen F 𝒰 mm i g ≫
      pullback.fst F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) =
      yoneda.map (g ≫ 𝒰.f i) ≫ (F.marking mm).hom :=
  pullback.lift_fst _ _ _

include hem in
/-- The pulled-back marked section, as a map of functor points, composed with the chart
base-change isomorphism, is the map induced by the marking. -/
theorem chartPresheafBaseChangeIsoGen_inv_marking (mm : Fin n) (i : 𝒰.I₀) {W : Scheme.{u}}
    (g : W ⟶ 𝒰.X i) :
    yoneda.map (((P i).pullback g).marking mm) ≫
        (chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).inv =
      markingPresheafHomGen F 𝒰 mm i g := by
  refine pullback.hom_ext ?_ ?_
  · calc (yoneda.map (((P i).pullback g).marking mm) ≫
            (chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).inv) ≫
            pullback.fst F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i))
        = yoneda.map (((P i).pullback g).marking mm) ≫
            ((chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).inv ≫
              pullback.fst F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i))) :=
          Category.assoc _ _ _
      _ = yoneda.map (((P i).pullback g).marking mm) ≫
            (yoneda.map (Limits.pullback.fst (P i).toBase g) ≫
              (e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) :=
          congrArg (fun x => yoneda.map (((P i).pullback g).marking mm) ≫ x)
            (chartPresheafBaseChangeIsoGen_inv_fst F 𝒰 P e he i g)
      _ = (yoneda.map (((P i).pullback g).marking mm) ≫
            yoneda.map (Limits.pullback.fst (P i).toBase g)) ≫
            ((e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) :=
          (Category.assoc _ _ _).symm
      _ = yoneda.map ((((P i).pullback g).marking mm) ≫
            Limits.pullback.fst (P i).toBase g) ≫
            ((e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) :=
          congrArg (fun x => x ≫ ((e i).inv ≫ pullback.fst F.space.hom.hom
            (yoneda.map (𝒰.f i)))) (yoneda.map_comp _ _).symm
      _ = yoneda.map (g ≫ (P i).marking mm) ≫
            ((e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) :=
          congrArg (fun x => yoneda.map x ≫ ((e i).inv ≫
            pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))))
            (PointedPrestableFamily.pullback_marking_fst (P i) g mm)
      _ = (yoneda.map g ≫ yoneda.map ((P i).marking mm)) ≫
            ((e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) :=
          congrArg (fun x => x ≫ ((e i).inv ≫
            pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)))) (yoneda.map_comp _ _)
      _ = yoneda.map g ≫
            (yoneda.map ((P i).marking mm) ≫
              (e i).inv ≫ pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i))) :=
          Category.assoc _ _ _
      _ = yoneda.map g ≫ (yoneda.map (𝒰.f i) ≫ (F.marking mm).hom) :=
          congrArg (fun x => yoneda.map g ≫ x) (hem i mm)
      _ = (yoneda.map g ≫ yoneda.map (𝒰.f i)) ≫ (F.marking mm).hom :=
          (Category.assoc _ _ _).symm
      _ = yoneda.map (g ≫ 𝒰.f i) ≫ (F.marking mm).hom :=
          congrArg (fun x => x ≫ (F.marking mm).hom) (yoneda.map_comp _ _)
      _ = markingPresheafHomGen F 𝒰 mm i g ≫
            pullback.fst F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) :=
          (markingPresheafHomGen_hom_fst F 𝒰 mm i g).symm
  · calc (yoneda.map (((P i).pullback g).marking mm) ≫
            (chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).inv) ≫
            pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i))
        = yoneda.map (((P i).pullback g).marking mm) ≫
            ((chartPresheafBaseChangeIsoGen F 𝒰 P e he i g).inv ≫
              pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i))) :=
          Category.assoc _ _ _
      _ = yoneda.map (((P i).pullback g).marking mm) ≫
            yoneda.map (Limits.pullback.snd (P i).toBase g) :=
          congrArg (fun x => yoneda.map (((P i).pullback g).marking mm) ≫ x)
            (chartPresheafBaseChangeIsoGen_inv_snd F 𝒰 P e he i g)
      _ = yoneda.map ((((P i).pullback g).marking mm) ≫
            Limits.pullback.snd (P i).toBase g) :=
          (yoneda.map_comp _ _).symm
      _ = yoneda.map (𝟙 W) :=
          congrArg yoneda.map
            (PointedPrestableFamily.pullback_marking_snd (P i) g mm)
      _ = 𝟙 (yoneda.obj W) := yoneda.map_id W
      _ = markingPresheafHomGen F 𝒰 mm i g ≫
            pullback.snd F.space.hom.hom (yoneda.map (g ≫ 𝒰.f i)) :=
          (markingPresheafHomGen_hom_snd F 𝒰 mm i g).symm

omit hem in
/-- The marking-induced map of functor points commutes with the transport across the overlap. -/
theorem markingPresheafHomGen_transport (mm : Fin n) {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    markingPresheafHomGen F 𝒰 mm i α ≫
        (overlapTransportGen F 𝒰 i j α β hαβ).hom =
      markingPresheafHomGen F 𝒰 mm j β := by
  refine pullback.hom_ext ?_ ?_
  · calc (markingPresheafHomGen F 𝒰 mm i α ≫
            (overlapTransportGen F 𝒰 i j α β hαβ).hom) ≫
            pullback.fst F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j))
        = markingPresheafHomGen F 𝒰 mm i α ≫
            ((overlapTransportGen F 𝒰 i j α β hαβ).hom ≫
              pullback.fst F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j))) :=
          Category.assoc _ _ _
      _ = markingPresheafHomGen F 𝒰 mm i α ≫
            pullback.fst F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) :=
          congrArg (fun x => markingPresheafHomGen F 𝒰 mm i α ≫ x)
            (overlapTransportGen_hom_fst F 𝒰 i j α β hαβ)
      _ = yoneda.map (α ≫ 𝒰.f i) ≫ (F.marking mm).hom :=
          markingPresheafHomGen_hom_fst F 𝒰 mm i α
      _ = yoneda.map (β ≫ 𝒰.f j) ≫ (F.marking mm).hom :=
          congrArg (fun x => x ≫ (F.marking mm).hom) (chartOverlap_condition 𝒰 i j α β hαβ)
      _ = (markingPresheafHomGen F 𝒰 mm j β) ≫
            pullback.fst F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j)) :=
          (markingPresheafHomGen_hom_fst F 𝒰 mm j β).symm
  · calc (markingPresheafHomGen F 𝒰 mm i α ≫
            (overlapTransportGen F 𝒰 i j α β hαβ).hom) ≫
            pullback.snd F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j))
        = markingPresheafHomGen F 𝒰 mm i α ≫
            ((overlapTransportGen F 𝒰 i j α β hαβ).hom ≫
              pullback.snd F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j))) :=
          Category.assoc _ _ _
      _ = markingPresheafHomGen F 𝒰 mm i α ≫
            pullback.snd F.space.hom.hom (yoneda.map (α ≫ 𝒰.f i)) :=
          congrArg (fun x => markingPresheafHomGen F 𝒰 mm i α ≫ x)
            (overlapTransportGen_hom_snd F 𝒰 i j α β hαβ)
      _ = 𝟙 _ := markingPresheafHomGen_hom_snd F 𝒰 mm i α
      _ = (markingPresheafHomGen F 𝒰 mm j β) ≫
            pullback.snd F.space.hom.hom (yoneda.map (β ≫ 𝒰.f j)) :=
          (markingPresheafHomGen_hom_snd F 𝒰 mm j β).symm

include e he hem
/-- The scheme-level overlap isomorphism takes the pulled-back markings to each other. -/
theorem schemeOverlapIsoGen_hom_marking (mm : Fin n) {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    ((P i).pullback α).marking mm ≫
        (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom =
      ((P j).pullback β).marking mm := by
  apply Yoneda.fullyFaithful.map_injective
  have hθ : yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom =
      (overlapPresheafIsoGen F 𝒰 P e he i j α β hαβ).hom := by
    unfold schemeOverlapIsoGen
    simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  have hmark := chartPresheafBaseChangeIsoGen_inv_marking F 𝒰 P e he hem
  have h1 : yoneda.map (((P i).pullback α).marking mm ≫
        (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom) =
      yoneda.map (((P i).pullback α).marking mm) ≫
        yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom :=
    yoneda.map_comp _ _
  have h2 := h1.trans
    (congrArg (fun x => yoneda.map (((P i).pullback α).marking mm) ≫ x) hθ)
  have h4 := h2.trans
    (congrArg (fun x => yoneda.map (((P i).pullback α).marking mm) ≫ x)
      (overlapPresheafIsoGen_hom F 𝒰 P e he i j α β hαβ))
  have h6 := h4.trans (Category.assoc _ _ _).symm
  have h8 := h6.trans
    (congrArg (fun x => x ≫ ((overlapTransportGen F 𝒰 i j α β hαβ).hom ≫
      (chartPresheafBaseChangeIsoGen F 𝒰 P e he j β).hom))
      (hmark mm i α))
  have h10 := h8.trans (Category.assoc _ _ _).symm
  have h12 := h10.trans
    (congrArg (fun x => x ≫ (chartPresheafBaseChangeIsoGen F 𝒰 P e he j β).hom)
      (markingPresheafHomGen_transport F 𝒰 mm i j α β hαβ))
  have h14 := h12.trans
    (congrArg (fun x => x ≫ (chartPresheafBaseChangeIsoGen F 𝒰 P e he j β).hom)
      (hmark mm j β).symm)
  have h16 := h14.trans (Category.assoc _ _ _)
  have h18 := h16.trans
    (congrArg (fun x => yoneda.map (((P j).pullback β).marking mm) ≫ x)
      (Iso.inv_hom_id (chartPresheafBaseChangeIsoGen F 𝒰 P e he j β)))
  exact h18.trans (Category.comp_id _)

end GeneralChartOverlap

section ChartCotangentPullback

/-- The chart base-change morphism of the marked-section cotangent lines is an
isomorphism, since the pulled-back square is a pullback. -/
theorem chartCotangentPullback_isIsoGen {S' : Scheme.{u}} {n : ℕ} (mm : Fin n)
    (P : PointedPrestableFamily S' n) {W : Scheme.{u}} (g : W ⟶ S') :
    IsIso (schemeSectionCotangentPullback P.toBase (P.marking mm)
      (P.pullback g).toBase ((P.pullback g).marking mm)
      g (Limits.pullback.fst P.toBase g) g
      pullback.condition (PointedPrestableFamily.pullback_marking_fst P g mm)) :=
  schemeSectionCotangentPullback_isIso_of_isPullback _ _ _ _ _ _ _ _ _
    (IsPullback.of_hasPullback P.toBase g)

/-- The chart base-change isomorphism of marked-section cotangent lines. -/
noncomputable def chartCotangentPullbackIsoGen {S' : Scheme.{u}} {n : ℕ} (mm : Fin n)
    (P : PointedPrestableFamily S' n) {W : Scheme.{u}} (g : W ⟶ S') :
    (Scheme.Modules.pullback g).obj
        (gwMarkedSectionCotangentLine.{u} P.toBase (P.marking mm)) ≅
      gwMarkedSectionCotangentLine.{u} (P.pullback g).toBase
        ((P.pullback g).marking mm) :=
  haveI := chartCotangentPullback_isIsoGen mm P g
  asIso (schemeSectionCotangentPullback P.toBase (P.marking mm)
    (P.pullback g).toBase ((P.pullback g).marking mm)
    g (Limits.pullback.fst P.toBase g) g
    pullback.condition (PointedPrestableFamily.pullback_marking_fst P g mm))

end ChartCotangentPullback

section GeneralChartCotangentTransition

variable {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n)
    (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    (hem : ∀ i (k : Fin n), yoneda.map ((P i).marking k) ≫ (e i).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
      yoneda.map (𝒰.f i) ≫ (F.marking k).hom)

/-- The overlap isomorphism between the marked-section cotangent lines of the two
pulled-back chart families over a common test base. -/
noncomputable def overlapLineIsoGen (mm : Fin n) {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    gwMarkedSectionCotangentLine.{u} ((P i).pullback α).toBase
        (((P i).pullback α).marking mm) ≅
      gwMarkedSectionCotangentLine.{u} ((P j).pullback β).toBase
        (((P j).pullback β).marking mm) := by
  let iso := schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ
  have hbase : iso.hom ≫ ((P j).pullback β).toBase = ((P i).pullback α).toBase ≫ 𝟙 W := by
    rw [Category.comp_id]
    exact schemeOverlapIsoGen_hom_snd F 𝒰 P e he i j α β hαβ
  have hmark : ((P i).pullback α).marking mm ≫ iso.hom =
      𝟙 W ≫ ((P j).pullback β).marking mm := by
    rw [Category.id_comp]
    exact schemeOverlapIsoGen_hom_marking (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he) (hem := hem)
      (mm := mm) (i := i) (j := j) (α := α) (β := β) (hαβ := hαβ)
  have hcart : IsPullback iso.hom ((P i).pullback α).toBase ((P j).pullback β).toBase (𝟙 W) :=
    IsPullback.of_horiz_isIso ⟨hbase⟩
  haveI : IsIso (schemeSectionCotangentPullback
      ((P j).pullback β).toBase (((P j).pullback β).marking mm)
      ((P i).pullback α).toBase (((P i).pullback α).marking mm)
      (𝟙 W) iso.hom (𝟙 W) hbase hmark) :=
    schemeSectionCotangentPullback_isIso_of_isPullback _ _ _ _ _ _ _ _ _ hcart
  exact (asIso (schemeSectionCotangentPullback
      ((P j).pullback β).toBase (((P j).pullback β).marking mm)
      ((P i).pullback α).toBase (((P i).pullback α).marking mm)
      (𝟙 W) iso.hom (𝟙 W) hbase hmark)).symm ≪≫
    (Scheme.Modules.pullbackId W).app _

/-- The canonical overlap identification of the pulled-back chart cotangent lines along two
maps `α, β` over the same test base. -/
noncomputable def chartCotangentTransitionGen (mm : Fin n) {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    (Scheme.Modules.pullback α).obj
        (gwMarkedSectionCotangentLine.{u} (P i).toBase ((P i).marking mm)) ≅
      (Scheme.Modules.pullback β).obj
        (gwMarkedSectionCotangentLine.{u} (P j).toBase ((P j).marking mm)) :=
  chartCotangentPullbackIsoGen mm (P i) α ≪≫
    overlapLineIsoGen (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he) (hem := hem)
      (mm := mm) (i := i) (j := j) (α := α) (β := β) (hαβ := hαβ) ≪≫
      (chartCotangentPullbackIsoGen mm (P j) β).symm

end GeneralChartCotangentTransition
private lemma overlapTransportGen_cocycle
    {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n)
    (𝒰 : Scheme.Cover Scheme.etalePrecoverage T) {W : Scheme.{u}}
    (i j k : 𝒰.I₀) (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (γ : W ⟶ 𝒰.X k)
    (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) (hβγ : β ≫ 𝒰.f j = γ ≫ 𝒰.f k)
    (hαγ : α ≫ 𝒰.f i = γ ≫ 𝒰.f k) :
    (overlapTransportGen F 𝒰 i j α β hαβ).hom ≫
        (overlapTransportGen F 𝒰 j k β γ hβγ).hom =
      (overlapTransportGen F 𝒰 i k α γ hαγ).hom := by
  apply Limits.pullback.hom_ext
  · simp only [Category.assoc, overlapTransportGen_hom_fst]
  · simp only [Category.assoc, overlapTransportGen_hom_snd]

private lemma overlapTransportGen_iso_cocycle
    {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n)
    (𝒰 : Scheme.Cover Scheme.etalePrecoverage T) {W : Scheme.{u}}
    (i j k : 𝒰.I₀) (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (γ : W ⟶ 𝒰.X k)
    (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) (hβγ : β ≫ 𝒰.f j = γ ≫ 𝒰.f k)
    (hαγ : α ≫ 𝒰.f i = γ ≫ 𝒰.f k) :
    overlapTransportGen F 𝒰 i j α β hαβ ≪≫
        overlapTransportGen F 𝒰 j k β γ hβγ =
      overlapTransportGen F 𝒰 i k α γ hαγ := by
  apply Iso.ext
  rw [Iso.trans_hom]
  exact overlapTransportGen_cocycle F 𝒰 i j k α β γ hαβ hβγ hαγ

private lemma overlapPresheafIsoGen_trans
    {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n)
    (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    {W : Scheme.{u}} (i j k : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (γ : W ⟶ 𝒰.X k)
    (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j)
    (hβγ : β ≫ 𝒰.f j = γ ≫ 𝒰.f k)
    (hαγ : α ≫ 𝒰.f i = γ ≫ 𝒰.f k) :
    (overlapPresheafIsoGen F 𝒰 P e he i j α β hαβ) ≪≫
        (overlapPresheafIsoGen F 𝒰 P e he j k β γ hβγ) =
      overlapPresheafIsoGen F 𝒰 P e he i k α γ hαγ := by
  simp only [overlapPresheafIsoGen, Iso.trans_assoc,
    Iso.self_symm_id_assoc]
  rw [← Iso.trans_assoc (overlapTransportGen F 𝒰 i j α β hαβ)
    (overlapTransportGen F 𝒰 j k β γ hβγ)
    (chartPresheafBaseChangeIsoGen F 𝒰 P e he k γ)]
  rw [overlapTransportGen_iso_cocycle F 𝒰 i j k α β γ hαβ hβγ hαγ]

private lemma schemeOverlapIsoGen_trans
    {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n)
    (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    {W : Scheme.{u}} (i j k : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (γ : W ⟶ 𝒰.X k)
    (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j)
    (hβγ : β ≫ 𝒰.f j = γ ≫ 𝒰.f k)
    (hαγ : α ≫ 𝒰.f i = γ ≫ 𝒰.f k) :
    (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ) ≪≫
        (schemeOverlapIsoGen F 𝒰 P e he j k β γ hβγ) =
      schemeOverlapIsoGen F 𝒰 P e he i k α γ hαγ := by
  apply Iso.ext
  apply Yoneda.fullyFaithful.map_injective
  have h12 : yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom =
      (overlapPresheafIsoGen F 𝒰 P e he i j α β hαβ).hom := by
    unfold schemeOverlapIsoGen
    simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  have h23 : yoneda.map (schemeOverlapIsoGen F 𝒰 P e he j k β γ hβγ).hom =
      (overlapPresheafIsoGen F 𝒰 P e he j k β γ hβγ).hom := by
    unfold schemeOverlapIsoGen
    simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  have h13 : yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i k α γ hαγ).hom =
      (overlapPresheafIsoGen F 𝒰 P e he i k α γ hαγ).hom := by
    unfold schemeOverlapIsoGen
    simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  calc
    yoneda.map ((schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ ≪≫
        schemeOverlapIsoGen F 𝒰 P e he j k β γ hβγ).hom)
        = yoneda.map ((schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom ≫
            (schemeOverlapIsoGen F 𝒰 P e he j k β γ hβγ).hom) := by rw [Iso.trans_hom]
    _ = yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom ≫
          yoneda.map (schemeOverlapIsoGen F 𝒰 P e he j k β γ hβγ).hom := by
          rw [yoneda.map_comp]
    _ = (overlapPresheafIsoGen F 𝒰 P e he i j α β hαβ).hom ≫
          (overlapPresheafIsoGen F 𝒰 P e he j k β γ hβγ).hom := by rw [h12, h23]
    _ = (overlapPresheafIsoGen F 𝒰 P e he i k α γ hαγ).hom := by
          rw [← Iso.trans_hom]
          exact congrArg Iso.hom
            (overlapPresheafIsoGen_trans F 𝒰 P e he i j k α β γ hαβ hβγ hαγ)
    _ = yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i k α γ hαγ).hom := h13.symm

private noncomputable def pointedSectionPullback {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n)
    (φ : P.total ≅ Q.total)
    (hπ : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    (Scheme.Modules.pullback (𝟙 W)).obj
        (gwMarkedSectionCotangentLine Q.toBase (Q.marking i)) ⟶
      gwMarkedSectionCotangentLine P.toBase (P.marking i) :=
  schemeSectionCotangentPullback Q.toBase (Q.marking i)
    P.toBase (P.marking i) (𝟙 W) φ.hom (𝟙 W) hπ hσ

private noncomputable def pointedSectionPullbackIso {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n)
    (φ : P.total ≅ Q.total)
    (hπ : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    (Scheme.Modules.pullback (𝟙 W)).obj
        (gwMarkedSectionCotangentLine Q.toBase (Q.marking i)) ≅
      gwMarkedSectionCotangentLine P.toBase (P.marking i) := by
  have hcart : IsPullback φ.hom P.toBase Q.toBase (𝟙 W) :=
    IsPullback.of_horiz_isIso ⟨hπ⟩
  haveI : IsIso (pointedSectionPullback i P Q φ hπ hσ) :=
    schemeSectionCotangentPullback_isIso_of_isPullback _ _ _ _ _ _ _ _ _ hcart
  exact asIso (pointedSectionPullback i P Q φ hπ hσ)

private lemma pointedSectionPullbackIso_hom {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n) (φ : P.total ≅ Q.total)
    (hπ : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    (pointedSectionPullbackIso i P Q φ hπ hσ).hom =
      pointedSectionPullback i P Q φ hπ hσ := rfl

private noncomputable def pointedMarkedLineIsoRaw {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n)
    (φ : P.total ≅ Q.total)
    (hπ : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    gwMarkedSectionCotangentLine P.toBase (P.marking i) ≅
      gwMarkedSectionCotangentLine Q.toBase (Q.marking i) :=
  (pointedSectionPullbackIso i P Q φ hπ hσ).symm ≪≫
    (Scheme.Modules.pullbackId W).app (gwMarkedSectionCotangentLine Q.toBase (Q.marking i))

noncomputable def pointedMarkedLineIso {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n)
    (φ : P.total ≅ Q.total)
    (hbase : φ.hom ≫ Q.toBase = P.toBase)
    (hmark : ∀ k, P.marking k ≫ φ.hom = Q.marking k) :
    gwMarkedSectionCotangentLine P.toBase (P.marking i) ≅
      gwMarkedSectionCotangentLine Q.toBase (Q.marking i) :=
  pointedMarkedLineIsoRaw i P Q φ
    (by rw [Category.comp_id]; exact hbase)
    (by rw [Category.id_comp]; exact hmark i)

private lemma pointedSectionPullback_congr_proofs {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n) (φ : P.total ≅ Q.total)
    (hπ hπ' : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ hσ' : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    pointedSectionPullback i P Q φ hπ hσ = pointedSectionPullback i P Q φ hπ' hσ' :=
  schemeSectionCotangentPullback_congr_proofs _ _ _ _ _ _ _ hπ hπ' hσ hσ'

private lemma pointedSectionPullbackIso_congr {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n) (φ : P.total ≅ Q.total)
    (hπ hπ' : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ hσ' : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    pointedSectionPullbackIso i P Q φ hπ hσ =
      pointedSectionPullbackIso i P Q φ hπ' hσ' := by
  apply Iso.ext
  rw [pointedSectionPullbackIso_hom]

private lemma pointedMarkedLineIsoRaw_hom {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n) (φ : P.total ≅ Q.total)
    (hπ : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    (pointedMarkedLineIsoRaw i P Q φ hπ hσ).hom =
      (pointedSectionPullbackIso i P Q φ hπ hσ).inv ≫
        (Scheme.Modules.pullbackId W).hom.app
          (gwMarkedSectionCotangentLine Q.toBase (Q.marking i)) := rfl

private lemma eqToHom_pullback_eq_pullbackCongr_hom {X Y : Scheme.{u}}
    {a b : X ⟶ Y} (hf : a = b) (M : Y.Modules) :
    eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) hf) =
      (Scheme.Modules.pullbackCongr hf).hom.app M := by
  cases hf
  simp [Scheme.Modules.pullbackCongr]

private lemma eqToHom_pullback_eq_pullbackCongr_hom_apply {X Y : Scheme.{u}}
    {a b : X ⟶ Y} (hf : a = b) (M : Y.Modules) :
    (eqToIso (congrArg (fun k => (Scheme.Modules.pullback k).obj M) hf)).hom =
      ((Scheme.Modules.pullbackCongr hf).app M).hom := by
  simp only [eqToIso.hom]
  exact eqToHom_pullback_eq_pullbackCongr_hom hf M


private lemma pullbackId_pullback_eq {W : Scheme.{u}} (M : W.Modules) :
    (Scheme.Modules.pullbackId W).hom.app ((Scheme.Modules.pullback (𝟙 W)).obj M) =
      (Scheme.Modules.pullbackComp (𝟙 W) (𝟙 W)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id (𝟙 W))).hom.app M := by
  have h1 := Scheme.Modules.pullbackComp_id_hom (a := 𝟙 W) (M := M)
  have hnat := (Scheme.Modules.pullbackId W).hom.naturality
    ((Scheme.Modules.pullbackId W).hom.app M)
  have h2 : (Scheme.Modules.pullback (𝟙 W)).map
        ((Scheme.Modules.pullbackId W).hom.app M) =
      (Scheme.Modules.pullbackId W).hom.app
        ((Scheme.Modules.pullback (𝟙 W)).obj M) := by
    apply (cancel_mono ((Scheme.Modules.pullbackId W).hom.app M)).mp
    simpa only [Functor.id_map, Functor.id_obj] using hnat
  rw [h1]
  exact h2.symm


private lemma pointedMarkedLineIsoRaw_congr {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n) (φ : P.total ≅ Q.total)
    (hπ hπ' : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ hσ' : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    pointedMarkedLineIsoRaw i P Q φ hπ hσ =
      pointedMarkedLineIsoRaw i P Q φ hπ' hσ' := by
  simp only [pointedMarkedLineIsoRaw]

private lemma pointedMarkedLineIso_eq_raw {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n) (φ : P.total ≅ Q.total)
    (hbase : φ.hom ≫ Q.toBase = P.toBase)
    (hmark : ∀ k, P.marking k ≫ φ.hom = Q.marking k)
    (hπ : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W)
    (hσ : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i) :
    pointedMarkedLineIso i P Q φ hbase hmark = pointedMarkedLineIsoRaw i P Q φ hπ hσ := by
  unfold pointedMarkedLineIso
  exact pointedMarkedLineIsoRaw_congr i P Q φ _ hπ _ hσ

private lemma pointedMarkedLineIso_congr_iso {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q : PointedPrestableFamily W n) {φ ψ : P.total ≅ Q.total} (h : φ = ψ)
    (hbaseφ : φ.hom ≫ Q.toBase = P.toBase)
    (hmarkφ : ∀ k, P.marking k ≫ φ.hom = Q.marking k)
    (hbaseψ : ψ.hom ≫ Q.toBase = P.toBase)
    (hmarkψ : ∀ k, P.marking k ≫ ψ.hom = Q.marking k) :
    pointedMarkedLineIso i P Q φ hbaseφ hmarkφ =
      pointedMarkedLineIso i P Q ψ hbaseψ hmarkψ := by
  subst h
  rfl

private lemma iso_symm_symm {C : Type*} [Category C] {X Y : C} (α : X ≅ Y) :
    α.symm.symm = α := rfl

private lemma pointedMarkedLineIso_comp {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P Q R : PointedPrestableFamily W n)
    (φ : P.total ≅ Q.total) (ψ : Q.total ≅ R.total)
    (hbaseφ : φ.hom ≫ Q.toBase = P.toBase)
    (hmarkφ : ∀ k, P.marking k ≫ φ.hom = Q.marking k)
    (hbaseψ : ψ.hom ≫ R.toBase = Q.toBase)
    (hmarkψ : ∀ k, Q.marking k ≫ ψ.hom = R.marking k)
    (hbaseω : (φ ≪≫ ψ).hom ≫ R.toBase = P.toBase)
    (hmarkω : ∀ k, P.marking k ≫ (φ ≪≫ ψ).hom = R.marking k) :
    pointedMarkedLineIso i P R (φ ≪≫ ψ) hbaseω hmarkω =
      pointedMarkedLineIso i P Q φ hbaseφ hmarkφ ≪≫
        pointedMarkedLineIso i Q R ψ hbaseψ hmarkψ := by
  apply Iso.ext
  let hπφ : φ.hom ≫ Q.toBase = P.toBase ≫ 𝟙 W := by
    rw [Category.comp_id]; exact hbaseφ
  let hσφ : P.marking i ≫ φ.hom = 𝟙 W ≫ Q.marking i := by
    rw [Category.id_comp]; exact hmarkφ i
  let hπψ : ψ.hom ≫ R.toBase = Q.toBase ≫ 𝟙 W := by
    rw [Category.comp_id]; exact hbaseψ
  let hσψ : Q.marking i ≫ ψ.hom = 𝟙 W ≫ R.marking i := by
    rw [Category.id_comp]; exact hmarkψ i
  let hπω : (φ ≪≫ ψ).hom ≫ R.toBase = P.toBase ≫ 𝟙 W := by
    rw [Category.comp_id]; exact hbaseω
  let hσω : P.marking i ≫ (φ ≪≫ ψ).hom = 𝟙 W ≫ R.marking i := by
    rw [Category.id_comp]; exact hmarkω i
  let sp1 := pointedSectionPullback i P Q φ hπφ hσφ
  let sp2 := pointedSectionPullback i Q R ψ hπψ hσψ
  let sp3 := pointedSectionPullback i P R (φ ≪≫ ψ) hπω hσω
  let e1 := pointedSectionPullbackIso i P Q φ hπφ hσφ
  let e2 := pointedSectionPullbackIso i Q R ψ hπψ hσψ
  let e3 := pointedSectionPullbackIso i P R (φ ≪≫ ψ) hπω hσω
  let E := Scheme.Modules.pullback (𝟙 W)
  let LR := gwMarkedSectionCotangentLine R.toBase (R.marking i)
  let LQ := gwMarkedSectionCotangentLine Q.toBase (Q.marking i)
  let LP := gwMarkedSectionCotangentLine P.toBase (P.marking i)
  let c : E.obj (E.obj LR) ≅ (Scheme.Modules.pullback ((𝟙 W) ≫ (𝟙 W))).obj LR :=
    (Scheme.Modules.pullbackComp (𝟙 W) (𝟙 W)).app LR
  let Rcongr : (Scheme.Modules.pullback ((𝟙 W) ≫ (𝟙 W))).obj LR ≅ E.obj LR :=
    (Scheme.Modules.pullbackCongr (Category.comp_id (𝟙 W))).app LR
  let ηQ := (Scheme.Modules.pullbackId W).hom.app LQ
  let ηR := (Scheme.Modules.pullbackId W).hom.app LR
  let ηELR := (Scheme.Modules.pullbackId W).hom.app (E.obj LR)
  -- The composite pullback comparison from the composition of the two cartesian squares.
  let hπbig : (φ.hom ≫ ψ.hom) ≫ R.toBase = P.toBase ≫ ((𝟙 W) ≫ (𝟙 W)) := by
    simp only [Category.assoc, Category.comp_id, Category.id_comp, hbaseψ, hbaseφ]
  let hσbig : P.marking i ≫ (φ.hom ≫ ψ.hom) =
      ((𝟙 W) ≫ (𝟙 W)) ≫ R.marking i := by
    simp only [← Category.assoc, Category.comp_id, Category.id_comp, hmarkφ i, hmarkψ i]
  have hcomp := schemeSectionCotangentPullback_comp
    (R.toBase) (R.marking i) (Q.toBase) (Q.marking i)
    (P.toBase) (P.marking i)
    (𝟙 W) ψ.hom (𝟙 W) hπψ hσψ
    (𝟙 W) φ.hom (𝟙 W) hπφ hσφ hπbig hσbig
  -- Identify the huge map with the canonical one having base `𝟙 W`.
  have hcongr := schemeSectionCotangentPullback_congr_maps
    (R.toBase) (R.marking i) (P.toBase) (P.marking i)
    (f := (𝟙 W) ≫ (𝟙 W)) (f' := 𝟙 W) (hf := Category.comp_id (𝟙 W))
    (φ := φ.hom ≫ ψ.hom) (φ' := (φ ≪≫ ψ).hom) (hφ := by rw [Iso.trans_hom])
    (g := (𝟙 W) ≫ (𝟙 W)) (g' := 𝟙 W) (hg := Category.comp_id (𝟙 W))
    hπbig hπω hσbig hσω
  have hsp3big : schemeSectionCotangentPullback R.toBase (R.marking i)
      P.toBase (P.marking i) ((𝟙 W) ≫ (𝟙 W)) (φ.hom ≫ ψ.hom)
      ((𝟙 W) ≫ (𝟙 W)) hπbig hσbig = Rcongr.hom ≫ sp3 := by
    refine hcongr.trans ?_
    congr 1
  have hsp3 : sp3 = Rcongr.inv ≫ c.inv ≫ E.map sp2 ≫ sp1 := by
    have h : Rcongr.hom ≫ sp3 = c.inv ≫ E.map sp2 ≫ sp1 := by
      rw [← hsp3big]
      exact hcomp
    calc
      sp3 = Rcongr.inv ≫ (Rcongr.hom ≫ sp3) := by
        rw [← Category.assoc, Rcongr.inv_hom_id, Category.id_comp]
      _ = Rcongr.inv ≫ (c.inv ≫ E.map sp2 ≫ sp1) := by rw [h]
      _ = Rcongr.inv ≫ c.inv ≫ E.map sp2 ≫ sp1 := by simp only [Category.assoc]
  -- Inverses: `e3.inv = e1.inv ≫ E.map e2.inv ≫ ηELR`.
  have he3_iso : e3 = Rcongr.symm ≪≫ c.symm ≪≫ E.mapIso e2 ≪≫ e1 := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      pointedSectionPullbackIso_hom]
    exact hsp3
  have he3_symm : e3.symm = e1.symm ≪≫ (E.mapIso e2).symm ≪≫ c ≪≫ Rcongr := by
    rw [he3_iso]
    simp only [Iso.trans_symm, iso_symm_symm, Iso.trans_assoc]
  have he3_inv : e3.inv =
      e1.inv ≫ E.map e2.inv ≫ c.hom ≫ Rcongr.hom := by
    rw [← Iso.symm_hom, he3_symm]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  have hpid : c.hom ≫ Rcongr.hom = ηELR := by
    simpa only [c, Rcongr, ηELR, Iso.app_hom] using
      (pullbackId_pullback_eq (W := W) (M := LR)).symm
  have hnat : E.map e2.inv ≫ ηELR = ηQ ≫ e2.inv := by
    simpa only [Functor.id_map] using
      ((Scheme.Modules.pullbackId W).hom.naturality e2.inv)
  have he3_inv' : e3.inv = e1.inv ≫ ηQ ≫ e2.inv := by
    rw [he3_inv]
    calc
      e1.inv ≫ E.map e2.inv ≫ c.hom ≫ Rcongr.hom
          = (e1.inv ≫ E.map e2.inv) ≫ (c.hom ≫ Rcongr.hom) := by
            simp only [Category.assoc]
      _ = (e1.inv ≫ E.map e2.inv) ≫ ηELR := by rw [hpid]
      _ = e1.inv ≫ (E.map e2.inv ≫ ηELR) := by rw [Category.assoc]
      _ = e1.inv ≫ (ηQ ≫ e2.inv) := by rw [hnat]
      _ = e1.inv ≫ ηQ ≫ e2.inv := by simp only [Category.assoc]
  -- Rewrite the two sides and finish.
  rw [pointedMarkedLineIso_eq_raw i P R (φ ≪≫ ψ) hbaseω hmarkω hπω hσω,
    pointedMarkedLineIso_eq_raw i P Q φ hbaseφ hmarkφ hπφ hσφ,
    pointedMarkedLineIso_eq_raw i Q R ψ hbaseψ hmarkψ hπψ hσψ]
  simp only [Iso.trans_hom, pointedMarkedLineIsoRaw_hom]
  change e3.inv ≫ ηR = (e1.inv ≫ ηQ) ≫ e2.inv ≫ ηR
  rw [he3_inv']
  simp only [Category.assoc]

section PointedLineBasic

private lemma pointedMarkedLineIso_refl {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    (P : PointedPrestableFamily W n)
    (hbase : (Iso.refl P.total).hom ≫ P.toBase = P.toBase)
    (hmark : ∀ k, P.marking k ≫ (Iso.refl P.total).hom = P.marking k) :
    pointedMarkedLineIso i P P (Iso.refl P.total) hbase hmark = Iso.refl _ := by
  apply Iso.ext
  let hπ : (Iso.refl P.total).hom ≫ P.toBase = P.toBase ≫ 𝟙 W := by
    rw [Iso.refl_hom, Category.id_comp, Category.comp_id]
  let hσ : P.marking i ≫ (Iso.refl P.total).hom = 𝟙 W ≫ P.marking i := by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
  rw [pointedMarkedLineIso_eq_raw i P P (Iso.refl P.total) hbase hmark hπ hσ]
  have hhom := pointedMarkedLineIsoRaw_hom i P P (Iso.refl P.total) hπ hσ
  rw [hhom]
  let hπ0 : 𝟙 P.total ≫ P.toBase = P.toBase ≫ 𝟙 W := by simp
  let hσ0 : P.marking i ≫ 𝟙 P.total = 𝟙 W ≫ P.marking i := by simp
  have hsp : pointedSectionPullback i P P (Iso.refl P.total) hπ hσ =
      (Scheme.Modules.pullbackId W).hom.app
        (gwMarkedSectionCotangentLine P.toBase (P.marking i)) := by
    rw [show pointedSectionPullback i P P (Iso.refl P.total) hπ hσ =
      pointedSectionPullback i P P (Iso.refl P.total) hπ0 hσ0 from
        pointedSectionPullback_congr_proofs i P P _ hπ hπ0 hσ hσ0]
    have h := schemeSectionCotangentPullback_id P.toBase (P.marking i) hπ0 hσ0
    simpa only [pointedSectionPullback, Iso.refl_hom] using h
  have he : pointedSectionPullbackIso i P P (Iso.refl P.total) hπ hσ =
      (Scheme.Modules.pullbackId W).app
        (gwMarkedSectionCotangentLine P.toBase (P.marking i)) := by
    apply Iso.ext
    rw [pointedSectionPullbackIso_hom, Iso.app_hom, hsp]
  rw [he]
  simpa only [Iso.app_hom, Iso.refl_hom, Functor.id_obj] using Iso.inv_hom_id
    ((Scheme.Modules.pullbackId W).app
      (gwMarkedSectionCotangentLine P.toBase (P.marking i)))

end PointedLineBasic

section OverlapLineBasic

private lemma overlapTransportGen_self_hom {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    {W : Scheme.{u}} (i : 𝒰.I₀) (α : W ⟶ 𝒰.X i)
    (h : α ≫ 𝒰.f i = α ≫ 𝒰.f i) :
    (overlapTransportGen F 𝒰 i i α α h).hom = 𝟙 _ := by
  apply Limits.pullback.hom_ext
  · simp only [overlapTransportGen_hom_fst, Category.id_comp]
  · simp only [overlapTransportGen_hom_snd, Category.id_comp]

private lemma schemeOverlapIsoGen_self {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    {W : Scheme.{u}} (i : 𝒰.I₀) (α : W ⟶ 𝒰.X i)
    (h : α ≫ 𝒰.f i = α ≫ 𝒰.f i) :
    schemeOverlapIsoGen F 𝒰 P e he i i α α h = Iso.refl _ := by
  apply Iso.ext
  apply Yoneda.fullyFaithful.map_injective
  have hθ : yoneda.map (schemeOverlapIsoGen F 𝒰 P e he i i α α h).hom =
      (overlapPresheafIsoGen F 𝒰 P e he i i α α h).hom := by
    unfold schemeOverlapIsoGen
    simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  rw [hθ]
  simp only [overlapPresheafIsoGen, Iso.trans_hom, Iso.symm_hom]
  rw [overlapTransportGen_self_hom F 𝒰 i α h]
  simp only [Category.id_comp, Category.comp_id]
  exact Iso.inv_hom_id (chartPresheafBaseChangeIsoGen F 𝒰 P e he i α)

private noncomputable def schemeOverlapTotalIso {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    ((P i).pullback α).total ≅ ((P j).pullback β).total :=
  eqToIso (PointedPrestableFamily.pullback_total (P i) α) ≪≫
    schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ ≪≫
    eqToIso (PointedPrestableFamily.pullback_total (P j) β).symm

private lemma schemeOverlapTotalIso_hom_snd {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    (schemeOverlapTotalIso F 𝒰 P e he i j α β hαβ).hom ≫
        ((P j).pullback β).toBase =
      ((P i).pullback α).toBase := by
  simp only [schemeOverlapTotalIso, Iso.trans_hom, eqToIso.hom, Category.assoc,
    PointedPrestableFamily.pullback_total, PointedPrestableFamily.pullback_toBase,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  exact schemeOverlapIsoGen_hom_snd F 𝒰 P e he i j α β hαβ

private lemma schemeOverlapTotalIso_hom_marking {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    (hem : ∀ i (k : Fin n), yoneda.map ((P i).marking k) ≫ (e i).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
      yoneda.map (𝒰.f i) ≫ (F.marking k).hom)
    (mm : Fin n) {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    ((P i).pullback α).marking mm ≫
        (schemeOverlapTotalIso F 𝒰 P e he i j α β hαβ).hom =
      ((P j).pullback β).marking mm := by
  simp only [schemeOverlapTotalIso, Iso.trans_hom, eqToIso.hom, Category.assoc,
    PointedPrestableFamily.pullback_total, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact schemeOverlapIsoGen_hom_marking (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he)
    (hem := hem) mm i j α β hαβ

private lemma overlapLineIsoGen_eq_pointed {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    (hem : ∀ i (k : Fin n), yoneda.map ((P i).marking k) ≫ (e i).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
      yoneda.map (𝒰.f i) ≫ (F.marking k).hom)
    (mm : Fin n) {W : Scheme.{u}} (i j : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j) :
    overlapLineIsoGen (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he) (hem := hem)
      mm i j α β hαβ =
    pointedMarkedLineIso mm ((P i).pullback α) ((P j).pullback β)
      (schemeOverlapTotalIso F 𝒰 P e he i j α β hαβ)
      (schemeOverlapTotalIso_hom_snd F 𝒰 P e he i j α β hαβ)
      (fun k => schemeOverlapTotalIso_hom_marking F 𝒰 P e he hem k i j α β hαβ) := by
  apply Iso.ext
  rfl

private lemma overlapLineIsoGen_self {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    (hem : ∀ i (k : Fin n), yoneda.map ((P i).marking k) ≫ (e i).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
      yoneda.map (𝒰.f i) ≫ (F.marking k).hom)
    (mm : Fin n) {W : Scheme.{u}} (i : 𝒰.I₀) (α : W ⟶ 𝒰.X i)
    (h : α ≫ 𝒰.f i = α ≫ 𝒰.f i) :
    overlapLineIsoGen (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he) (hem := hem)
      mm i i α α h = Iso.refl _ := by
  rw [overlapLineIsoGen_eq_pointed F 𝒰 P e he hem mm i i α α h]
  have heq : schemeOverlapTotalIso F 𝒰 P e he i i α α h = Iso.refl _ := by
    apply Iso.ext
    simp only [schemeOverlapTotalIso, Iso.trans_hom, eqToIso.hom]
    have hscheme := schemeOverlapIsoGen_self F 𝒰 P e he i α h
    rw [hscheme]
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    simp [eqToHom_trans]
  exact (pointedMarkedLineIso_congr_iso mm ((P i).pullback α) ((P i).pullback α)
      heq
      (schemeOverlapTotalIso_hom_snd F 𝒰 P e he i i α α h)
      (fun k => schemeOverlapTotalIso_hom_marking F 𝒰 P e he hem k i i α α h)
      (by rw [Iso.refl_hom, Category.id_comp])
      (by intro k; rw [Iso.refl_hom, Category.comp_id])).trans
    (pointedMarkedLineIso_refl mm ((P i).pullback α)
      (by rw [Iso.refl_hom, Category.id_comp])
      (by intro k; rw [Iso.refl_hom, Category.comp_id]))

private lemma schemeOverlapTotalIso_trans {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    {W : Scheme.{u}} (i j k : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (γ : W ⟶ 𝒰.X k)
    (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j)
    (hβγ : β ≫ 𝒰.f j = γ ≫ 𝒰.f k)
    (hαγ : α ≫ 𝒰.f i = γ ≫ 𝒰.f k) :
    schemeOverlapTotalIso F 𝒰 P e he i j α β hαβ ≪≫
        schemeOverlapTotalIso F 𝒰 P e he j k β γ hβγ =
      schemeOverlapTotalIso F 𝒰 P e he i k α γ hαγ := by
  apply Iso.ext
  have htrans := schemeOverlapIsoGen_trans F 𝒰 P e he i j k α β γ hαβ hβγ hαγ
  have hhom : (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom ≫
      (schemeOverlapIsoGen F 𝒰 P e he j k β γ hβγ).hom =
      (schemeOverlapIsoGen F 𝒰 P e he i k α γ hαγ).hom := by
    simpa only [Iso.trans_hom] using congrArg Iso.hom htrans
  simp only [schemeOverlapTotalIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  let ei := PointedPrestableFamily.pullback_total (P i) α
  let ej := PointedPrestableFamily.pullback_total (P j) β
  let ek := PointedPrestableFamily.pullback_total (P k) γ
  let A := eqToHom ei
  let As := eqToHom ei.symm
  let B := eqToHom ej
  let Bs := eqToHom ej.symm
  let C := eqToHom ek
  let Cs := eqToHom ek.symm
  let Mij := (schemeOverlapIsoGen F 𝒰 P e he i j α β hαβ).hom
  let Mjk := (schemeOverlapIsoGen F 𝒰 P e he j k β γ hβγ).hom
  let Mik := (schemeOverlapIsoGen F 𝒰 P e he i k α γ hαγ).hom
  have hcancel : Bs ≫ B = 𝟙 _ := eqToHom_symm_comp ej
  change A ≫ Mij ≫ Bs ≫ B ≫ Mjk ≫ Cs = A ≫ Mik ≫ Cs
  calc
    A ≫ Mij ≫ Bs ≫ B ≫ Mjk ≫ Cs
        = A ≫ Mij ≫ (Bs ≫ B) ≫ Mjk ≫ Cs := by simp only [Category.assoc]
    _ = A ≫ Mij ≫ 𝟙 _ ≫ Mjk ≫ Cs := by rw [hcancel]
    _ = A ≫ Mij ≫ Mjk ≫ Cs := by simp only [Category.id_comp]
    _ = A ≫ (Mij ≫ Mjk) ≫ Cs := by simp only [Category.assoc]
    _ = A ≫ Mik ≫ Cs := by rw [hhom]

private lemma overlapLineIsoGen_trans {T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily T n) (𝒰 : Scheme.Cover Scheme.etalePrecoverage T)
    (P : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (e : ∀ i : 𝒰.I₀, pullback F.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total)
    (he : ∀ i, (e i).hom ≫ yoneda.map (P i).toBase =
      pullback.snd F.space.hom.hom (yoneda.map (𝒰.f i)))
    (hem : ∀ i (k : Fin n), yoneda.map ((P i).marking k) ≫ (e i).inv ≫
        pullback.fst F.space.hom.hom (yoneda.map (𝒰.f i)) =
      yoneda.map (𝒰.f i) ≫ (F.marking k).hom)
    (mm : Fin n) {W : Scheme.{u}} (i j k : 𝒰.I₀)
    (α : W ⟶ 𝒰.X i) (β : W ⟶ 𝒰.X j) (γ : W ⟶ 𝒰.X k)
    (hαβ : α ≫ 𝒰.f i = β ≫ 𝒰.f j)
    (hβγ : β ≫ 𝒰.f j = γ ≫ 𝒰.f k)
    (hαγ : α ≫ 𝒰.f i = γ ≫ 𝒰.f k) :
    overlapLineIsoGen (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he) (hem := hem)
        mm i j α β hαβ ≪≫
      overlapLineIsoGen (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he) (hem := hem)
        mm j k β γ hβγ =
    overlapLineIsoGen (F := F) (𝒰 := 𝒰) (P := P) (e := e) (he := he) (hem := hem)
        mm i k α γ hαγ := by
  rw [overlapLineIsoGen_eq_pointed F 𝒰 P e he hem mm i j α β hαβ,
    overlapLineIsoGen_eq_pointed F 𝒰 P e he hem mm j k β γ hβγ,
    overlapLineIsoGen_eq_pointed F 𝒰 P e he hem mm i k α γ hαγ]
  let Tij := schemeOverlapTotalIso F 𝒰 P e he i j α β hαβ
  let Tjk := schemeOverlapTotalIso F 𝒰 P e he j k β γ hβγ
  let Tik := schemeOverlapTotalIso F 𝒰 P e he i k α γ hαγ
  have hbaseij := schemeOverlapTotalIso_hom_snd F 𝒰 P e he i j α β hαβ
  have hbasejk := schemeOverlapTotalIso_hom_snd F 𝒰 P e he j k β γ hβγ
  have hbaseik := schemeOverlapTotalIso_hom_snd F 𝒰 P e he i k α γ hαγ
  have hmarkij : ∀ kk, ((P i).pullback α).marking kk ≫ Tij.hom = ((P j).pullback β).marking kk :=
    fun kk => schemeOverlapTotalIso_hom_marking F 𝒰 P e he hem kk i j α β hαβ
  have hmarkjk : ∀ kk, ((P j).pullback β).marking kk ≫ Tjk.hom = ((P k).pullback γ).marking kk :=
    fun kk => schemeOverlapTotalIso_hom_marking F 𝒰 P e he hem kk j k β γ hβγ
  have hmarkik : ∀ kk, ((P i).pullback α).marking kk ≫ Tik.hom = ((P k).pullback γ).marking kk :=
    fun kk => schemeOverlapTotalIso_hom_marking F 𝒰 P e he hem kk i k α γ hαγ
  have hbaseω : (Tij ≪≫ Tjk).hom ≫ ((P k).pullback γ).toBase =
      ((P i).pullback α).toBase := by
    rw [Iso.trans_hom]
    change (Tij.hom ≫ Tjk.hom) ≫ ((P k).pullback γ).toBase = _
    rw [Category.assoc, hbasejk, hbaseij]
  have hmarkω : ∀ kk, ((P i).pullback α).marking kk ≫ (Tij ≪≫ Tjk).hom =
      ((P k).pullback γ).marking kk := by
    intro kk
    rw [Iso.trans_hom]
    change ((P i).pullback α).marking kk ≫ (Tij.hom ≫ Tjk.hom) = _
    rw [← Category.assoc, hmarkij kk, hmarkjk kk]
  have hcomp := pointedMarkedLineIso_comp mm
    ((P i).pullback α) ((P j).pullback β) ((P k).pullback γ)
    Tij Tjk hbaseij hmarkij hbasejk hmarkjk hbaseω hmarkω
  rw [← hcomp]
  have htransIso : Tij ≪≫ Tjk = Tik :=
    schemeOverlapTotalIso_trans F 𝒰 P e he i j k α β γ hαβ hβγ hαγ
  exact pointedMarkedLineIso_congr_iso mm ((P i).pullback α) ((P k).pullback γ)
    htransIso hbaseω hmarkω hbaseik hmarkik

end OverlapLineBasic


/-- The underlying map of a `chartCotangentPullbackIsoGen` is the canonical pullback of the
marked-section cotangent line. -/
theorem chartCotangentPullbackIsoGen_hom {S' : Scheme.{u}} {n : ℕ} (mm : Fin n)
    (P : PointedPrestableFamily S' n) {W : Scheme.{u}} (g : W ⟶ S') :
    (chartCotangentPullbackIsoGen mm P g).hom =
      schemeSectionCotangentPullback P.toBase (P.marking mm)
        (P.pullback g).toBase ((P.pullback g).marking mm)
        g (Limits.pullback.fst P.toBase g) g
        pullback.condition (PointedPrestableFamily.pullback_marking_fst P g mm) := by
  haveI := chartCotangentPullback_isIsoGen mm P g
  unfold chartCotangentPullbackIsoGen
  exact asIso_hom _

/-- The total-space isomorphism underlying an isomorphism of pointed prestable families. -/
noncomputable def pointedMarkedLineIsoOfIsoScheme {W : Scheme.{u}} {n : ℕ}
    {P Q : PointedPrestableFamily W n} (φ : P ≅ Q) : P.total ≅ Q.total :=
  { hom := φ.hom.hom
    inv := φ.inv.hom
    hom_inv_id := congrArg (fun m : P ⟶ P => m.hom) φ.hom_inv_id
    inv_hom_id := congrArg (fun m : Q ⟶ Q => m.hom) φ.inv_hom_id }

/-- The canonical marked-section line isomorphism attached to an isomorphism of pointed
prestable families over the same base. -/
noncomputable def pointedMarkedLineIsoOfIso {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    {P Q : PointedPrestableFamily W n} (φ : P ≅ Q) :
    gwMarkedSectionCotangentLine P.toBase (P.marking i) ≅
      gwMarkedSectionCotangentLine Q.toBase (Q.marking i) :=
  pointedMarkedLineIso i P Q (pointedMarkedLineIsoOfIsoScheme φ)
    φ.hom.hom_comp_toBase φ.hom.marking_comp_hom

/-- The underlying morphism of `pointedMarkedLineIsoOfIso`. -/
private lemma pointedMarkedLineIsoOfIso_hom {W : Scheme.{u}} {n : ℕ} (i : Fin n)
    {P Q : PointedPrestableFamily W n} (φ : P ≅ Q) :
    (pointedMarkedLineIsoOfIso i φ).hom =
      (pointedSectionPullbackIso i P Q (pointedMarkedLineIsoOfIsoScheme φ)
        (by rw [Category.comp_id]; exact φ.hom.hom_comp_toBase)
        (by rw [Category.id_comp]; exact φ.hom.marking_comp_hom i)).inv ≫
      (Scheme.Modules.pullbackId W).hom.app
        (gwMarkedSectionCotangentLine Q.toBase (Q.marking i)) := by
  unfold pointedMarkedLineIsoOfIso
  rw [pointedMarkedLineIso_eq_raw i P Q (pointedMarkedLineIsoOfIsoScheme φ)
    φ.hom.hom_comp_toBase φ.hom.marking_comp_hom
    (by rw [Category.comp_id]; exact φ.hom.hom_comp_toBase)
    (by rw [Category.id_comp]; exact φ.hom.marking_comp_hom i)]
  rw [pointedMarkedLineIsoRaw_hom]

/-- Pulling a chart base-change square back along the identity is unitarially transparent. -/
private lemma pullbackComp_id_inv_comp_map_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules)
    (φ : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (Scheme.Modules.pullbackComp (𝟙 X) f).inv.app M ≫
        (Scheme.Modules.pullback (𝟙 X)).map φ =
      eqToHom (by simp) ≫ φ ≫ (Scheme.Modules.pullbackId X).inv.app N := by
  have hnat := (Scheme.Modules.pullbackId X).hom.naturality φ
  simp only [Functor.id_map] at hnat
  have hmap : (Scheme.Modules.pullback (𝟙 X)).map φ =
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback f).obj M) ≫ φ ≫
        (Scheme.Modules.pullbackId X).inv.app N := by
    calc
      (Scheme.Modules.pullback (𝟙 X)).map φ
          = (Scheme.Modules.pullback (𝟙 X)).map φ ≫
              (Scheme.Modules.pullbackId X).hom.app N ≫
              (Scheme.Modules.pullbackId X).inv.app N := by
            rw [Iso.hom_inv_id_app, Category.comp_id]
      _ = ((Scheme.Modules.pullback (𝟙 X)).map φ ≫
              (Scheme.Modules.pullbackId X).hom.app N) ≫
              (Scheme.Modules.pullbackId X).inv.app N := by rw [Category.assoc]
      _ = ((Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback f).obj M) ≫ φ) ≫
              (Scheme.Modules.pullbackId X).inv.app N := by rw [hnat]
      _ = (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback f).obj M) ≫
              (φ ≫ (Scheme.Modules.pullbackId X).inv.app N) := by rw [Category.assoc]
  rw [hmap, ← Category.assoc]
  rw [Scheme.Modules.pseudofunctor_right_unitality_app f M]

/-- The first projection of `pullbackCompIso` is the composite of the two first projections. -/
private lemma pullbackCompIso_hom_comp_fst {S W W' : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (f : W ⟶ S) (g : W' ⟶ W) :
    (TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackCompIso P f g).hom.hom ≫
        Limits.pullback.fst P.toBase (g ≫ f) =
      Limits.pullback.fst (P.pullback f).toBase g ≫ Limits.pullback.fst P.toBase f := by
  rw [TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackCompIso_hom_hom]
  simpa only [PointedPrestableFamily.pullback, PointedPrestableFamily.pullback_total,
    PointedPrestableFamily.pullback_toBase] using
    (CategoryTheory.Limits.pullbackLeftPullbackSndIso_hom_fst P.toBase f g)

/-- Naturality of the chart base-change isomorphism under a further base change. -/
theorem chartCotangentPullbackIsoGen_pull {S W W' : Scheme.{u}} {n : ℕ} (mm : Fin n)
    (P : PointedPrestableFamily S n) (f : W ⟶ S) (g : W' ⟶ W) :
    (chartCotangentPullbackIsoGen mm P (g ≫ f)).hom =
      (Scheme.Modules.pullbackComp g f).inv.app
          (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) ≫
        (Scheme.Modules.pullback g).map
          (chartCotangentPullbackIsoGen mm P f).hom ≫
        (chartCotangentPullbackIsoGen mm (P.pullback f) g).hom ≫
        (pointedMarkedLineIsoOfIso mm
          (TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackCompIso P f g)).hom := by
  rw [chartCotangentPullbackIsoGen_hom mm P (g ≫ f)]
  rw [chartCotangentPullbackIsoGen_hom mm P f]
  rw [chartCotangentPullbackIsoGen_hom mm (P.pullback f) g]
  -- The composite square through the iterated pullback.
  have hπbig : (Limits.pullback.fst (P.pullback f).toBase g ≫
        Limits.pullback.fst P.toBase f) ≫ P.toBase =
      ((P.pullback f).pullback g).toBase ≫ (g ≫ f) := by
    calc
      (Limits.pullback.fst (P.pullback f).toBase g ≫
            Limits.pullback.fst P.toBase f) ≫ P.toBase
          = Limits.pullback.fst (P.pullback f).toBase g ≫
              (Limits.pullback.fst P.toBase f ≫ P.toBase) :=
            Category.assoc _ _ _
      _ = Limits.pullback.fst (P.pullback f).toBase g ≫
              ((P.pullback f).toBase ≫ f) := by
            rw [pullback.condition, PointedPrestableFamily.pullback_toBase]
      _ = (Limits.pullback.fst (P.pullback f).toBase g ≫
              (P.pullback f).toBase) ≫ f := (Category.assoc _ _ _).symm
      _ = (((P.pullback f).pullback g).toBase ≫ g) ≫ f := by
            rw [pullback.condition (f := (P.pullback f).toBase) (g := g)]
            dsimp only [PointedPrestableFamily.pullback]
      _ = ((P.pullback f).pullback g).toBase ≫ (g ≫ f) :=
            Category.assoc _ _ _
  have hσbig : ((P.pullback f).pullback g).marking mm ≫
        (Limits.pullback.fst (P.pullback f).toBase g ≫ Limits.pullback.fst P.toBase f) =
      (g ≫ f) ≫ P.marking mm := by
    dsimp only [PointedPrestableFamily.pullback]
    rw [← Category.assoc]
    rw [pullback.lift_fst]
    rw [Category.assoc]
    rw [pullback.lift_fst]
    rw [Category.assoc]
  let S_big := schemeSectionCotangentPullback P.toBase (P.marking mm)
    ((P.pullback f).pullback g).toBase (((P.pullback f).pullback g).marking mm)
    (g ≫ f)
    (Limits.pullback.fst (P.pullback f).toBase g ≫ Limits.pullback.fst P.toBase f)
    (g ≫ f) hπbig hσbig
  have hcomp2 := schemeSectionCotangentPullback_comp
    (π1 := P.toBase) (σ1 := P.marking mm)
    (π2 := (P.pullback f).toBase) (σ2 := (P.pullback f).marking mm)
    (π3 := ((P.pullback f).pullback g).toBase)
    (σ3 := ((P.pullback f).pullback g).marking mm)
    (f21 := f) (φ21 := Limits.pullback.fst P.toBase f) (g21 := f)
    (hπ21 := pullback.condition)
    (hσ21 := PointedPrestableFamily.pullback_marking_fst P f mm)
    (f32 := g) (φ32 := Limits.pullback.fst (P.pullback f).toBase g) (g32 := g)
    (hπ32 := pullback.condition)
    (hσ32 := PointedPrestableFamily.pullback_marking_fst (P.pullback f) g mm)
    (hπ := hπbig) (hσ := hσbig)
  change S_big = _ at hcomp2
  -- The target-line isomorphism of the iterated pullback.
  let κ := TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackCompIso P f g
  let eκ := pointedMarkedLineIsoOfIsoScheme κ
  have hπκ : eκ.hom ≫ (P.pullback (g ≫ f)).toBase =
      ((P.pullback f).pullback g).toBase ≫ 𝟙 W' := by
    rw [Category.comp_id]
    exact κ.hom.hom_comp_toBase
  have hσκ : ((P.pullback f).pullback g).marking mm ≫ eκ.hom =
      𝟙 W' ≫ (P.pullback (g ≫ f)).marking mm := by
    rw [Category.id_comp]
    exact κ.hom.marking_comp_hom mm
  have hφeq : eκ.hom ≫ Limits.pullback.fst P.toBase (g ≫ f) =
      Limits.pullback.fst (P.pullback f).toBase g ≫ Limits.pullback.fst P.toBase f := by
    simpa only [eκ, κ, pointedMarkedLineIsoOfIsoScheme] using
      (pullbackCompIso_hom_comp_fst P f g)
  let S_T := schemeSectionCotangentPullback P.toBase (P.marking mm)
    (P.pullback (g ≫ f)).toBase ((P.pullback (g ≫ f)).marking mm)
    (g ≫ f) (Limits.pullback.fst P.toBase (g ≫ f)) (g ≫ f)
    pullback.condition (PointedPrestableFamily.pullback_marking_fst P (g ≫ f) mm)
  let T_fwd := pointedSectionPullback mm ((P.pullback f).pullback g)
    (P.pullback (g ≫ f)) eκ hπκ hσκ
  let T_iso := pointedSectionPullbackIso mm ((P.pullback f).pullback g)
    (P.pullback (g ≫ f)) eκ hπκ hσκ
  have hT_iso_hom : T_iso.hom = T_fwd := rfl
  -- Composition with the target-line isomorphism.
  have hπ1 : (eκ.hom ≫ Limits.pullback.fst P.toBase (g ≫ f)) ≫ P.toBase =
      ((P.pullback f).pullback g).toBase ≫ (𝟙 W' ≫ (g ≫ f)) := by
    rw [hφeq, Category.id_comp]
    exact hπbig
  have hσ1 : ((P.pullback f).pullback g).marking mm ≫
        (eκ.hom ≫ Limits.pullback.fst P.toBase (g ≫ f)) =
      (𝟙 W' ≫ (g ≫ f)) ≫ P.marking mm := by
    rw [hφeq, ← Category.assoc, Category.id_comp]
    exact hσbig
  have hcomp1 := schemeSectionCotangentPullback_comp
    (π1 := P.toBase) (σ1 := P.marking mm)
    (π2 := (P.pullback (g ≫ f)).toBase)
    (σ2 := (P.pullback (g ≫ f)).marking mm)
    (π3 := ((P.pullback f).pullback g).toBase)
    (σ3 := ((P.pullback f).pullback g).marking mm)
    (f21 := g ≫ f) (φ21 := Limits.pullback.fst P.toBase (g ≫ f)) (g21 := g ≫ f)
    (hπ21 := pullback.condition)
    (hσ21 := PointedPrestableFamily.pullback_marking_fst P (g ≫ f) mm)
    (f32 := 𝟙 W') (φ32 := eκ.hom) (g32 := 𝟙 W')
    (hπ32 := hπκ) (hσ32 := hσκ)
    (hπ := hπ1) (hσ := hσ1)
  -- Compare the composite square with `S_big`.
  have hcongr1 := schemeSectionCotangentPullback_congr_maps
    (π := P.toBase) (σ := P.marking mm)
    (π' := ((P.pullback f).pullback g).toBase)
    (σ' := ((P.pullback f).pullback g).marking mm)
    (f := 𝟙 W' ≫ (g ≫ f)) (f' := g ≫ f) (hf := Category.id_comp (g ≫ f))
    (φ := eκ.hom ≫ Limits.pullback.fst P.toBase (g ≫ f))
    (φ' := Limits.pullback.fst (P.pullback f).toBase g ≫ Limits.pullback.fst P.toBase f)
    (hφ := hφeq)
    (g := 𝟙 W' ≫ (g ≫ f)) (g' := g ≫ f) (hg := Category.id_comp (g ≫ f))
    hπ1 hπbig hσ1 hσbig
  -- Rewrite the unitarity side of `hcomp1`.
  have hunit := pullbackComp_id_inv_comp_map_eq (g ≫ f)
    (gwMarkedSectionCotangentLine P.toBase (P.marking mm))
    (gwMarkedSectionCotangentLine (P.pullback (g ≫ f)).toBase
      ((P.pullback (g ≫ f)).marking mm)) S_T
  have hpull1 : (Scheme.Modules.pullbackComp (𝟙 W') (g ≫ f)).inv.app
        (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) ≫
      (Scheme.Modules.pullback (𝟙 W')).map S_T ≫ T_fwd =
      eqToHom (by simp) ≫ S_T ≫ (Scheme.Modules.pullbackId W').inv.app
        (gwMarkedSectionCotangentLine (P.pullback (g ≫ f)).toBase
          ((P.pullback (g ≫ f)).marking mm)) ≫ T_fwd := by
    calc
      (Scheme.Modules.pullbackComp (𝟙 W') (g ≫ f)).inv.app
            (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) ≫
          (Scheme.Modules.pullback (𝟙 W')).map S_T ≫ T_fwd
          = ((Scheme.Modules.pullbackComp (𝟙 W') (g ≫ f)).inv.app
              (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) ≫
              (Scheme.Modules.pullback (𝟙 W')).map S_T) ≫ T_fwd :=
            (Category.assoc _ _ _).symm
      _ = (eqToHom (by simp) ≫ S_T ≫ (Scheme.Modules.pullbackId W').inv.app
              (gwMarkedSectionCotangentLine (P.pullback (g ≫ f)).toBase
                ((P.pullback (g ≫ f)).marking mm))) ≫ T_fwd := by rw [hunit]
      _ = _ := by simp only [Category.assoc]
  -- Conclude `S_big ≫ p.hom = S_T`.
  let hE : (Scheme.Modules.pullback (𝟙 W' ≫ (g ≫ f))).obj
        (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) =
      (Scheme.Modules.pullback (g ≫ f)).obj
        (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) :=
    congrArg (fun k : W' ⟶ S =>
      (Scheme.Modules.pullback k).obj
        (gwMarkedSectionCotangentLine P.toBase (P.marking mm)))
      (Category.id_comp (g ≫ f))
  have hp_hom : (pointedMarkedLineIsoOfIso mm κ).hom =
      T_iso.inv ≫ (Scheme.Modules.pullbackId W').hom.app
        (gwMarkedSectionCotangentLine (P.pullback (g ≫ f)).toBase
          ((P.pullback (g ≫ f)).marking mm)) := by
    rw [pointedMarkedLineIsoOfIso_hom mm κ]
  have hbig_T : S_big ≫ (pointedMarkedLineIsoOfIso mm κ).hom = S_T := by
    have h1 : S_big = S_T ≫ (Scheme.Modules.pullbackId W').inv.app
        (gwMarkedSectionCotangentLine (P.pullback (g ≫ f)).toBase
          ((P.pullback (g ≫ f)).marking mm)) ≫ T_fwd := by
      have hE1 : (eqToHom hE : _ ⟶ _) ≫ S_big =
          eqToHom (by simp) ≫
            (S_T ≫ (Scheme.Modules.pullbackId W').inv.app
              (gwMarkedSectionCotangentLine (P.pullback (g ≫ f)).toBase
                ((P.pullback (g ≫ f)).marking mm)) ≫ T_fwd) := by
        calc
          (eqToHom hE : _ ⟶ _) ≫ S_big
              = schemeSectionCotangentPullback P.toBase (P.marking mm)
                  ((P.pullback f).pullback g).toBase
                  (((P.pullback f).pullback g).marking mm)
                  (𝟙 W' ≫ (g ≫ f)) (eκ.hom ≫ Limits.pullback.fst P.toBase (g ≫ f))
                  (𝟙 W' ≫ (g ≫ f)) hπ1 hσ1 := by
                    rw [hcongr1]
          _ = (Scheme.Modules.pullbackComp (𝟙 W') (g ≫ f)).inv.app
                (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) ≫
              (Scheme.Modules.pullback (𝟙 W')).map S_T ≫ T_fwd := hcomp1
          _ = _ := hpull1
      have hcancel := congrArg
        (fun m => (eqToHom hE.symm : _ ⟶ _) ≫ m) hE1
      simpa only [← Category.assoc, eqToHom_symm_comp, Category.id_comp,
        eqToHom_refl] using hcancel
    rw [h1, hp_hom]
    simp only [Category.assoc]
    rw [← hT_iso_hom]
    rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id_app]
    simp only [Functor.id_obj, Category.comp_id]
  -- Finish the goal.
  change S_T = (Scheme.Modules.pullbackComp g f).inv.app
        (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) ≫
      (Scheme.Modules.pullback g).map
        (schemeSectionCotangentPullback P.toBase (P.marking mm)
          (P.pullback f).toBase ((P.pullback f).marking mm) f
          (Limits.pullback.fst P.toBase f) f pullback.condition
          (PointedPrestableFamily.pullback_marking_fst P f mm)) ≫
        schemeSectionCotangentPullback (P.pullback f).toBase
          ((P.pullback f).marking mm) ((P.pullback f).pullback g).toBase
          (((P.pullback f).pullback g).marking mm) g
          (Limits.pullback.fst (P.pullback f).toBase g) g pullback.condition
          (PointedPrestableFamily.pullback_marking_fst (P.pullback f) g mm) ≫
        (pointedMarkedLineIsoOfIso mm κ).hom
  have hcomp2' : S_big ≫ (pointedMarkedLineIsoOfIso mm κ).hom =
      (Scheme.Modules.pullbackComp g f).inv.app
          (gwMarkedSectionCotangentLine P.toBase (P.marking mm)) ≫
        (Scheme.Modules.pullback g).map
          (schemeSectionCotangentPullback P.toBase (P.marking mm)
            (P.pullback f).toBase ((P.pullback f).marking mm) f
            (Limits.pullback.fst P.toBase f) f pullback.condition
            (PointedPrestableFamily.pullback_marking_fst P f mm)) ≫
          schemeSectionCotangentPullback (P.pullback f).toBase
            ((P.pullback f).marking mm) ((P.pullback f).pullback g).toBase
            (((P.pullback f).pullback g).marking mm) g
            (Limits.pullback.fst (P.pullback f).toBase g) g pullback.condition
            (PointedPrestableFamily.pullback_marking_fst (P.pullback f) g mm) ≫
          (pointedMarkedLineIsoOfIso mm κ).hom := by
    rw [hcomp2]
    simp only [Category.assoc]
  exact hbig_T.symm.trans hcomp2'


end HodgeAtoms.Stack
