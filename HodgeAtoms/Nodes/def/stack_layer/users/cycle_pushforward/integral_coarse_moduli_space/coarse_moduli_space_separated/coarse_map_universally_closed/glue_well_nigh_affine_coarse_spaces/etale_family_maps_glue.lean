module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency.types false in
private theorem etaleFamPbSectionMap {A : AlgSpace.{u}} {I : Type u} {U : I → Scheme.{u}}
    {d : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ A} {i : I} {W Z : Scheme.{u}}
    (fst' : W ⟶ U i) (a : Z ⟶ W) :
    A.obj.map a.op ((d i).hom.app (op W) fst') = (d i).hom.app (op Z) (a ≫ fst') := by
  have hyon : ((yoneda.obj (U i)).map a.op) (fst') = a ≫ fst' := by
    simp only [yoneda_obj_map, TypeCat.ofHom_apply, Quiver.Hom.unop_op]
  have hmor : HEq ((AlgSpace.ofScheme.obj (U i)).obj.map a.op)
      ((yoneda.obj (U i)).map a.op) := by
    rw [AlgSpace.ofScheme_obj_obj]
  have hmap : ((AlgSpace.ofScheme.obj (U i)).obj.map a.op) (fst') = a ≫ fst' := by
    rw [eq_of_heq hmor]
    exact hyon
  have hfun := NatTrans.naturality_apply (d i).hom a.op (fst' : W ⟶ U i)
  rw [hmap] at hfun
  exact hfun.symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem etaleFamPbFstApp {M' : AlgSpace.{u}} {I : Type u} {U : I → Scheme.{u}}
    {g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M'} (k : I)
    (hEt : MorphismProperty.presheaf @Etale (g k).hom) (T : Scheme.{u})
    (x : M'.obj.obj (op T)) :
    (g k).hom.app (op (hEt.rep.pullback (yonedaEquiv.symm x)))
        (hEt.rep.fst' (yonedaEquiv.symm x)) =
      M'.obj.map (hEt.rep.snd (yonedaEquiv.symm x)).op x := by
  have hw : yoneda.map (hEt.rep.fst' (yonedaEquiv.symm x)) ≫ (g k).hom =
      yoneda.map (hEt.rep.snd (yonedaEquiv.symm x)) ≫ yonedaEquiv.symm x :=
    (hEt.rep.map_fst' (yonedaEquiv.symm x)).symm ▸ hEt.rep.w (yonedaEquiv.symm x)
  have hApp := NatTrans.congr_app hw (op (hEt.rep.pullback (yonedaEquiv.symm x)))
  have happ : ((yoneda.map (hEt.rep.fst' (yonedaEquiv.symm x)) ≫ (g k).hom).app
        (op (hEt.rep.pullback (yonedaEquiv.symm x)))) (𝟙 _) =
      ((yoneda.map (hEt.rep.snd (yonedaEquiv.symm x)) ≫ yonedaEquiv.symm x).app
        (op (hEt.rep.pullback (yonedaEquiv.symm x)))) (𝟙 _) :=
    congr_arg (fun f => f (𝟙 _)) hApp
  simp only [yoneda_map_app, NatTrans.comp_app, CategoryTheory.comp_apply,
    TypeCat.ofHom_apply, Category.id_comp] at happ
  exact happ

set_option backward.isDefEq.respectTransparency.types false in
private theorem etaleFamPbCover {M' : AlgSpace.{u}} {I : Type u} {U : I → Scheme.{u}}
    {g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M'}
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hCov : ∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom))
    (T : Scheme.{u}) (x : M'.obj.obj (op T)) :
    Sieve.ofArrows (fun i => (hEt i).rep.pullback (yonedaEquiv.symm x))
        (fun i => (hEt i).rep.snd (yonedaEquiv.symm x)) ∈ Scheme.fppfTopology T := by
  have hmem : Presieve.ofArrows (fun i => (hEt i).rep.pullback (yonedaEquiv.symm x))
      (fun i => (hEt i).rep.snd (yonedaEquiv.symm x)) ∈ Scheme.fppfPrecoverage T := by
    have h2 : (∀ y : T, ∃ i, y ∈ Set.range ((hEt i).rep.snd (yonedaEquiv.symm x))) ∧
        ∀ i, (@Flat ⊓ @LocallyOfFinitePresentation)
          ((hEt i).rep.snd (yonedaEquiv.symm x)) := by
      refine ⟨?_, fun i => ?_⟩
      · intro y
        obtain ⟨i, hi⟩ := hCov (Points.map (yonedaEquiv.symm x) (schemePoint T y))
        refine ⟨i, ?_⟩
        have hpre := chartPreimage_eq_sndRange (g i).hom (hEt i).rep (yonedaEquiv.symm x)
        exact hpre ▸ hi
      · have het : Etale ((hEt i).rep.snd (yonedaEquiv.symm x)) :=
          (hEt i).property_snd _
        exact ⟨(Etale.iff_flat_and_formallyUnramified.mp het).1,
          (Etale.iff_flat_and_formallyUnramified.mp het).2.2⟩
    have h3 := (Scheme.ofArrows_mem_precoverage_iff
      (@Flat ⊓ @LocallyOfFinitePresentation)).mpr h2
    simpa [Scheme.fppfPrecoverage] using h3
  exact Precoverage.generate_mem_toGrothendieck hmem

set_option backward.isDefEq.respectTransparency.types false in
private theorem etaleFamPbGlue {M' A : AlgSpace.{u}} {I : Type u} {U : I → Scheme.{u}}
    {g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M'}
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hCov : ∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom))
    {d : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ A}
    (hOverlap : ∀ (i j : I) (L : Scheme.{u}) (uᵢ : L ⟶ U i) (uⱼ : L ⟶ U j),
      (g i).hom.app (op L) uᵢ = (g j).hom.app (op L) uⱼ →
        (d i).hom.app (op L) uᵢ = (d j).hom.app (op L) uⱼ)
    (T : Scheme.{u}) (x : M'.obj.obj (op T)) :
    ∃! t : A.obj.obj (op T), ∀ i,
      A.obj.map ((hEt i).rep.snd (yonedaEquiv.symm x)).op t =
        (d i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
          ((hEt i).rep.fst' (yonedaEquiv.symm x)) := by
  have hcover := etaleFamPbCover hEt hCov T x
  have hsh : Presieve.IsSheafFor A.obj
      (Presieve.ofArrows (fun i => (hEt i).rep.pullback (yonedaEquiv.symm x))
        (fun i => (hEt i).rep.snd (yonedaEquiv.symm x))) :=
    (Presieve.isSheafFor_iff_generate _).mpr (A.property.isSheaf.isSheafFor _ hcover)
  refine (Presieve.isSheafFor_arrows_iff A.obj _).mp hsh _ ?_
  intro i j Z ai aj hab
  change Z ⟶ (hEt i).rep.pullback (yonedaEquiv.symm x) at ai
  change Z ⟶ (hEt j).rep.pullback (yonedaEquiv.symm x) at aj
  change ai ≫ (hEt i).rep.snd (yonedaEquiv.symm x) =
    aj ≫ (hEt j).rep.snd (yonedaEquiv.symm x) at hab
  show A.obj.map ai.op ((d i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
      ((hEt i).rep.fst' (yonedaEquiv.symm x))) =
    A.obj.map aj.op ((d j).hom.app (op ((hEt j).rep.pullback (yonedaEquiv.symm x)))
      ((hEt j).rep.fst' (yonedaEquiv.symm x)))
  rw [etaleFamPbSectionMap, etaleFamPbSectionMap]
  apply hOverlap i j Z (ai ≫ (hEt i).rep.fst' (yonedaEquiv.symm x))
    (aj ≫ (hEt j).rep.fst' (yonedaEquiv.symm x))
  have e : ∀ (k : I) (a : Z ⟶ (hEt k).rep.pullback (yonedaEquiv.symm x)),
      (g k).hom.app (op Z) (a ≫ (hEt k).rep.fst' (yonedaEquiv.symm x)) =
        M'.obj.map (a ≫ (hEt k).rep.snd (yonedaEquiv.symm x)).op x := by
    intro k a
    have hnat : (g k).hom.app (op Z) (a ≫ (hEt k).rep.fst' (yonedaEquiv.symm x)) =
        M'.obj.map a.op ((g k).hom.app (op ((hEt k).rep.pullback (yonedaEquiv.symm x)))
          ((hEt k).rep.fst' (yonedaEquiv.symm x))) :=
      NatTrans.naturality_apply (g k).hom a.op ((hEt k).rep.fst' (yonedaEquiv.symm x))
    rw [hnat, etaleFamPbFstApp k (hEt k) T x]
    simp only [op_comp, Functor.map_comp, CategoryTheory.comp_apply]
  rw [e i ai, e j aj, hab]

set_option backward.isDefEq.respectTransparency.types false in
private theorem etaleFamPbLift {M' : AlgSpace.{u}} {I : Type u} {U : I → Scheme.{u}}
    {g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M'}
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    {S T : Scheme.{u}} (f : S ⟶ T) (x : M'.obj.obj (op T)) (i : I) :
    ∃ ℓ : (hEt i).rep.pullback (yonedaEquiv.symm (M'.obj.map f.op x)) ⟶
        (hEt i).rep.pullback (yonedaEquiv.symm x),
      ℓ ≫ (hEt i).rep.snd (yonedaEquiv.symm x) =
        (hEt i).rep.snd (yonedaEquiv.symm (M'.obj.map f.op x)) ≫ f ∧
      ℓ ≫ (hEt i).rep.fst' (yonedaEquiv.symm x) =
        (hEt i).rep.fst' (yonedaEquiv.symm (M'.obj.map f.op x)) := by
  have hi : yoneda.map ((hEt i).rep.fst' (yonedaEquiv.symm (M'.obj.map f.op x))) ≫
        (g i).hom =
      yoneda.map ((hEt i).rep.snd (yonedaEquiv.symm (M'.obj.map f.op x)) ≫ f) ≫
        yonedaEquiv.symm x := by
    apply yonedaEquiv.injective
    show (g i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm (M'.obj.map f.op x))))
        (𝟙 _ ≫ (hEt i).rep.fst' (yonedaEquiv.symm (M'.obj.map f.op x))) =
      (yonedaEquiv.symm x).app (op ((hEt i).rep.pullback (yonedaEquiv.symm (M'.obj.map f.op x))))
        (𝟙 _ ≫ ((hEt i).rep.snd (yonedaEquiv.symm (M'.obj.map f.op x)) ≫ f))
    rw [Category.id_comp, Category.id_comp, etaleFamPbFstApp i (hEt i) S (M'.obj.map f.op x)]
    have eR : (yonedaEquiv.symm x).app
        (op ((hEt i).rep.pullback (yonedaEquiv.symm (M'.obj.map f.op x))))
        ((hEt i).rep.snd (yonedaEquiv.symm (M'.obj.map f.op x)) ≫ f) =
      M'.obj.map (((hEt i).rep.snd (yonedaEquiv.symm (M'.obj.map f.op x))) ≫ f).op x :=
      yonedaEquiv_symm_app_apply _ _ _
    rw [eR]
    simp only [op_comp, Functor.map_comp, CategoryTheory.comp_apply]
  exact ⟨(hEt i).rep.lift' _ _ hi, (hEt i).rep.lift'_snd _ _ hi,
    (hEt i).rep.lift'_fst _ _ hi⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Maps from schemes into an algebraic space, étale and jointly surjective on points, are an
effective epimorphic family: compatible maps out of the schemes into another algebraic space glue
to a unique map out of the base. -/
@[blueprint "etale_family_alg_space_maps_glue"]
theorem etaleFamily_algSpace_maps_glue
    (M' A : AlgSpace.{u}) {I : Type u} (U : I → Scheme.{u})
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M')
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hCov : ∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom))
    (d : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ A)
    (hOverlap : ∀ (i j : I) (L : Scheme.{u}) (uᵢ : L ⟶ U i) (uⱼ : L ⟶ U j),
      (g i).hom.app (op L) uᵢ = (g j).hom.app (op L) uⱼ →
        (d i).hom.app (op L) uᵢ = (d j).hom.app (op L) uⱼ) :
    ∃! φ : M' ⟶ A, ∀ i, g i ≫ φ = d i := by
  classical
  have hmapcomp : ∀ {Y Z W : Scheme.{u}} (a : Y ⟶ Z) (b : Z ⟶ W)
      (t : A.obj.obj (op W)),
      A.obj.map a.op (A.obj.map b.op t) = A.obj.map (a ≫ b).op t := by
    intro Y Z W a b t
    simp [op_comp]
  let φapp : ∀ (T : Scheme.{u}), M'.obj.obj (op T) → A.obj.obj (op T) :=
    fun T x => (etaleFamPbGlue hEt hCov hOverlap T x).choose
  have hφspec : ∀ (T : Scheme.{u}) (x : M'.obj.obj (op T)) (i : I),
      A.obj.map ((hEt i).rep.snd (yonedaEquiv.symm x)).op (φapp T x) =
        (d i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
          ((hEt i).rep.fst' (yonedaEquiv.symm x)) :=
    fun T x i => (etaleFamPbGlue hEt hCov hOverlap T x).choose_spec.1 i
  have hnatKey : ∀ {S T : Scheme.{u}} (f : S ⟶ T) (x : M'.obj.obj (op T)),
      A.obj.map f.op (φapp T x) = φapp S (M'.obj.map f.op x) := by
    intro S T f x
    refine (etaleFamPbGlue hEt hCov hOverlap S (M'.obj.map f.op x)).unique ?_ (hφspec S _)
    intro i
    obtain ⟨ℓ, hℓsnd, hℓfst⟩ := etaleFamPbLift hEt f x i
    calc A.obj.map ((hEt i).rep.snd (yonedaEquiv.symm (M'.obj.map f.op x))).op
          (A.obj.map f.op (φapp T x))
        = A.obj.map ℓ.op (A.obj.map ((hEt i).rep.snd (yonedaEquiv.symm x)).op (φapp T x)) := by
          rw [hmapcomp, hmapcomp, hℓsnd]
      _ = A.obj.map ℓ.op ((d i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
            ((hEt i).rep.fst' (yonedaEquiv.symm x))) :=
          congrArg (A.obj.map ℓ.op) (hφspec T x i)
      _ = (d i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm (M'.obj.map f.op x))))
            (ℓ ≫ (hEt i).rep.fst' (yonedaEquiv.symm x)) :=
          etaleFamPbSectionMap _ _
      _ = (d i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm (M'.obj.map f.op x))))
            ((hEt i).rep.fst' (yonedaEquiv.symm (M'.obj.map f.op x))) :=
          congrArg ((d i).hom.app
            (op ((hEt i).rep.pullback (yonedaEquiv.symm (M'.obj.map f.op x))))) hℓfst
  refine ⟨ObjectProperty.homMk {
    app := fun T => TypeCat.ofHom fun x => φapp T.unop x
    naturality := ?_ }, ?_, ?_⟩
  · intro X Y f
    ext x
    simpa using (hnatKey f.unop x).symm
  · intro i
    apply ObjectProperty.hom_ext
    ext T x
    show φapp T.unop ((g i).hom.app T x) = (d i).hom.app T x
    have hi : yoneda.map x ≫ (g i).hom =
        yoneda.map (𝟙 T.unop) ≫ yonedaEquiv.symm ((g i).hom.app T x) := by
      apply yonedaEquiv.injective
      show (g i).hom.app (op T.unop) (𝟙 T.unop ≫ x) =
        (yonedaEquiv.symm ((g i).hom.app T x)).app (op T.unop) (𝟙 T.unop ≫ 𝟙 T.unop)
      have eR : (yonedaEquiv.symm ((g i).hom.app T x)).app T (𝟙 T.unop) =
          M'.obj.map (𝟙 T.unop).op ((g i).hom.app T x) :=
        yonedaEquiv_symm_app_apply _ _ _
      rw [Category.id_comp, Category.id_comp]
      change (g i).hom.app (op T.unop) x =
        (yonedaEquiv.symm ((g i).hom.app T x)).app T (𝟙 T.unop)
      rw [eR]
      simp
    let σ := (hEt i).rep.lift' x (𝟙 T.unop) hi
    have hσfst : σ ≫ (hEt i).rep.fst' (yonedaEquiv.symm ((g i).hom.app T x)) = x :=
      (hEt i).rep.lift'_fst x (𝟙 T.unop) hi
    have hσsnd : σ ≫ (hEt i).rep.snd (yonedaEquiv.symm ((g i).hom.app T x)) = 𝟙 T.unop :=
      (hEt i).rep.lift'_snd x (𝟙 T.unop) hi
    have hspec := hφspec T.unop ((g i).hom.app T x) i
    calc φapp T.unop ((g i).hom.app T x)
        = A.obj.map (σ ≫ (hEt i).rep.snd (yonedaEquiv.symm ((g i).hom.app T x))).op
            (φapp T.unop ((g i).hom.app T x)) := by
          rw [hσsnd]
          simp
      _ = A.obj.map σ.op (A.obj.map
            ((hEt i).rep.snd (yonedaEquiv.symm ((g i).hom.app T x))).op
            (φapp T.unop ((g i).hom.app T x))) :=
          (hmapcomp σ _ _).symm
      _ = A.obj.map σ.op ((d i).hom.app
            (op ((hEt i).rep.pullback (yonedaEquiv.symm ((g i).hom.app T x))))
            ((hEt i).rep.fst' (yonedaEquiv.symm ((g i).hom.app T x)))) :=
          congrArg (A.obj.map σ.op) hspec
      _ = (d i).hom.app (op T.unop)
            (σ ≫ (hEt i).rep.fst' (yonedaEquiv.symm ((g i).hom.app T x))) :=
          etaleFamPbSectionMap _ _
      _ = (d i).hom.app T x := congrArg ((d i).hom.app (op T.unop)) hσfst
  · intro ψ hψ
    apply ObjectProperty.hom_ext
    ext T x
    show ψ.hom.app T x = φapp T.unop x
    refine (etaleFamPbGlue hEt hCov hOverlap T.unop x).unique ?_ (hφspec T.unop x)
    intro i
    calc A.obj.map ((hEt i).rep.snd (yonedaEquiv.symm x)).op (ψ.hom.app T x)
        = ψ.hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
            (M'.obj.map ((hEt i).rep.snd (yonedaEquiv.symm x)).op x) :=
          (ψ.hom.naturality_apply ((hEt i).rep.snd (yonedaEquiv.symm x)).op x).symm
      _ = ψ.hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
            ((g i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
              ((hEt i).rep.fst' (yonedaEquiv.symm x))) :=
          congrArg (ψ.hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x))))
            (etaleFamPbFstApp i (hEt i) T.unop x).symm
      _ = (d i).hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
            ((hEt i).rep.fst' (yonedaEquiv.symm x)) := by
          have happ := congrArg (fun (m : AlgSpace.ofScheme.obj (U i) ⟶ A) =>
            m.hom.app (op ((hEt i).rep.pullback (yonedaEquiv.symm x)))
              ((hEt i).rep.fst' (yonedaEquiv.symm x))) (hψ i)
          simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
            CategoryTheory.comp_apply] using happ

end HodgeAtoms.Stack
