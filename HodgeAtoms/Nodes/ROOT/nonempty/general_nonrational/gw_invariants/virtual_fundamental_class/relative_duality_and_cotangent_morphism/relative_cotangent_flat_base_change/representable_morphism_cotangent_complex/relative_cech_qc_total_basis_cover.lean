module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_sieve_covering
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.OpenImmersion

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

/-- Every chart of the total site is covered by a hypercover of affine charts. -/
theorem total_basis_cover
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    (V : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))) :
    ∃ 𝒰 : PreZeroHypercover.{u + 1} V,
      𝒰.sieve₀ ∈ (SimplicialSpaceEtaleSite.topology
        (strictifyRepresentedDiagram
          (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))) V ∧
      ∀ i, ∃ (A : Scheme.{u}) (_ : IsAffine A),
        Nonempty ((_root_.HodgeAtoms.Stack.SimplicialSpaceEtaleSite.obj (𝒰.X i)).left ≅
          AlgSpace.ofScheme.obj A) := by
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme.{u}) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
  let cV : Comma (𝟭 AlgSpace.{u}) D := SimplicialSpaceEtaleSite.obj V
  let S₀ : AlgSpace.{u} := cV.left
  obtain ⟨Sch, atlas, hatlas⟩ := S₀.property.exists_etaleAtlas
  have hpre : ∀ i : Sch.affineCover.I₀,
      MorphismProperty.presheaf @Etale (yoneda.map (Sch.affineCover.f i) ≫ atlas) := fun i => by
    have hc : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by
        have := hf
        have := hg
        infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) hatlas.etale
  let φ : ∀ i, AlgSpace.ofScheme.obj (Sch.affineCover.X i) ⟶ S₀ := fun i =>
    ObjectProperty.homMk (yoneda.map (Sch.affineCover.f i) ≫ atlas)
  have hφ : ∀ i, IsEtaleSpaceHom (φ i) := fun i =>
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ (hpre i))
  have hstruct : IsEtaleSpaceHom cV.hom := SimplicialSpaceEtaleSite.property V
  have hcomp : ∀ i, IsEtaleSpaceHom (φ i ≫ cV.hom) := fun i =>
    isEtaleSpaceHom_comp _ _ (hφ i) hstruct
  let commaW : Sch.affineCover.I₀ → Comma (𝟭 AlgSpace.{u}) D := fun i =>
    { left := AlgSpace.ofScheme.obj (Sch.affineCover.X i)
      right := cV.right
      hom := φ i ≫ cV.hom }
  let raw : ∀ i, commaW i ⟶ cV := fun i =>
    { left := φ i
      right := 𝟙 cV.right }
  let W : Sch.affineCover.I₀ → SimplicialSpaceEtaleSite _ := fun i =>
    SimplicialSpaceEtaleSite.mk (commaW i) (hcomp i)
  let g : ∀ i, W i ⟶ V := fun i =>
    SimplicialSpaceEtaleSite.homMk
      (eqToHom (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)) ≫ raw i)
  have hAff : ∀ i, ∃ (A : Scheme.{u}) (_ : IsAffine A),
      Nonempty ((SimplicialSpaceEtaleSite.obj (W i)).left ≅ AlgSpace.ofScheme.obj A) := fun i => by
    have h : (SimplicialSpaceEtaleSite.obj (W i) : Comma (𝟭 AlgSpace.{u}) D) = commaW i := by
      simp only [W]
      exact SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)
    refine ⟨Sch.affineCover.X i, inferInstance, ⟨?_⟩⟩
    rw [h]
  let P (W' : SimplicialSpaceEtaleSite D) :=
    ∃ (A : Scheme.{u}) (_ : IsAffine A),
      Nonempty ((SimplicialSpaceEtaleSite.obj W').left ≅ AlgSpace.ofScheme.obj A)
  let R : Presieve V := fun W' _ => P W'
  refine ⟨R.preZeroHypercover, ?_, fun j => j.property⟩
  have hsieve : R.preZeroHypercover.sieve₀ = Sieve.generate R := by
    rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, Sieve.generate]
    congr 1
    funext Z t
    rw [propext_iff]
    constructor
    · rintro ⟨T, a', b, hb, hab⟩
      obtain ⟨j⟩ := hb
      exact ⟨_, a', _, j.property, hab⟩
    · rintro ⟨T, a', b, hb, hab⟩
      exact ⟨T, a', b, Presieve.ofArrows.mk (⟨⟨T, b⟩, hb⟩ : R.uncurry), hab⟩
  rw [hsieve]
  refine relativeCechTotalSite_sieve_covering hS f hf a V (Sieve.generate R) ?_
  intro x
  have hleft : ∀ i, (SimplicialSpaceEtaleSite.obj (W i)).left =
      AlgSpace.ofScheme.obj (Sch.affineCover.X i) := fun i =>
    congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i))
  have hx : SimplicialSpaceEtaleSite.source.obj V = S₀ :=
    (SimplicialSpaceEtaleSite.source_obj V).trans
      (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V).symm)
  have hWi : ∀ i, SimplicialSpaceEtaleSite.source.obj (W i) =
      AlgSpace.ofScheme.obj (Sch.affineCover.X i) := fun i =>
    (SimplicialSpaceEtaleSite.source_obj (W i)).trans
      ((congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm).trans
        (hleft i))
  obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift hatlas
    (Points.map (eqToHom hx).hom x)
  have hφhom : (φ i).hom = yoneda.map (Sch.affineCover.f i) ≫ atlas := by
    show ((ObjectProperty.homMk (yoneda.map (Sch.affineCover.f i) ≫ atlas) :
      AlgSpace.ofScheme.obj (Sch.affineCover.X i) ⟶ S₀)).hom = _
    exact CategoryTheory.ObjectProperty.homMk_hom _
  refine ⟨W i, g i, ?_, ?_, Points.map (eqToHom (hWi i).symm).hom y, ?_⟩
  · exact ⟨W i, 𝟙 (W i), g i, hAff i, by simp⟩
  · have hobj : (SimplicialSpaceEtaleSite.obj (W i) : Comma (𝟭 AlgSpace.{u}) D) =
        commaW i := by
      simp only [W]
      exact SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)
    have hrr : (SimplicialSpaceEtaleSite.obj (W i)).right = cV.right :=
      (congrArg Comma.right hobj).trans rfl
    have hrawr : (raw i).right = 𝟙 cV.right := rfl
    have ehom : SimplicialSpaceEtaleSite.hom (g i) =
        eqToHom (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)) ≫ raw i :=
      SimplicialSpaceEtaleSite.hom_homMk _
    have hr2 : (SimplicialSpaceEtaleSite.hom (g i)).right = eqToHom hrr := by
      simp only [ehom, Comma.comp_right, Comma.eqToHom_right, hrawr]
      try exact (CategoryTheory.Category.comp_id _).trans (congrArg eqToHom (rfl :
        congrArg Comma.right (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)) = hrr))
    exact hr2 ▸ (inferInstance : IsIso (eqToHom hrr))
  · have hrawl : (raw i).left = φ i := rfl
    have hleft2 : (ObjectProperty.FullSubcategory.obj (W i)).left =
        AlgSpace.ofScheme.obj (Sch.affineCover.X i) :=
      (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i))).symm.trans (hleft i)
    have hleftV : (SimplicialSpaceEtaleSite.obj V).left = S₀ := rfl
    have hkey : eqToHom (hWi i).symm ≫ SimplicialSpaceEtaleSite.source.map (g i) =
        φ i ≫ eqToHom hx.symm := by
      have e1 := SimplicialSpaceEtaleSite.source_map (g i)
      have e2 := SimplicialSpaceEtaleSite.iota_map_homMk_left (U := W i) (V := V)
        (eqToHom (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)) ≫ raw i)
      exact (congrArg _ (e1.trans e2)).trans (by
        have eqh : ∀ {T T' : AlgSpace.{u}} (h : T = T'),
            (eqToHom h).hom = eqToHom (congrArg (fun U : AlgSpace => U.obj) h) := by
          intro T T' h; cases h; rfl
        have comp_hom : ∀ {T T' T'' : AlgSpace.{u}} (f : T ⟶ T') (g : T' ⟶ T''),
            (f ≫ g).hom = f.hom ≫ g.hom := by
          intro T T' T'' f g; cases f; cases g; rfl
        have hom_ext : ∀ {T T' : AlgSpace.{u}} {f g : T ⟶ T'}, f.hom = g.hom → f = g := by
          intro T T' f g h; cases f; cases g; congr 1
        apply hom_ext
        simp only [comp_hom, Comma.comp_left, Comma.eqToHom_left, eqh, hrawl]
        have stepA : eqToHom (congrArg (fun U : AlgSpace => U.obj) (hWi i).symm) ≫
              (eqToHom (congrArg (fun U : AlgSpace => U.obj)
                (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm)) ≫
                ((eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))) ≫
                  (φ i).hom) ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V))))) =
            eqToHom ((congrArg (fun U : AlgSpace => U.obj) (hWi i).symm).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm))) ≫
              ((eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))) ≫
                  (φ i).hom) ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))) :=
          (CategoryTheory.Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))) ≫
                  (φ i).hom) ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V))))) (eqToHom_trans _ _))
        have stepB : eqToHom ((congrArg (fun U : AlgSpace => U.obj) (hWi i).symm).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm))) ≫
              ((eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))) ≫
                  (φ i).hom) ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))) =
            eqToHom ((congrArg (fun U : AlgSpace => U.obj) (hWi i).symm).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm))) ≫
              (eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))) ≫
                ((φ i).hom ≫
                  eqToHom (congrArg (fun U : AlgSpace => U.obj)
                    (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V))))) :=
          congrArg _ (CategoryTheory.Category.assoc _ _ _)
        have stepC : eqToHom ((congrArg (fun U : AlgSpace => U.obj) (hWi i).symm).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm))) ≫
              (eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))) ≫
                ((φ i).hom ≫
                  eqToHom (congrArg (fun U : AlgSpace => U.obj)
                    (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V))))) =
            eqToHom (((congrArg (fun U : AlgSpace => U.obj) (hWi i).symm).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm))).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i))))) ≫
              ((φ i).hom ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))) :=
          (CategoryTheory.Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((φ i).hom ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V))))) (eqToHom_trans _ _))
        have stepD : eqToHom (((congrArg (fun U : AlgSpace => U.obj) (hWi i).symm).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm))).trans
                (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i))))) ≫
              ((φ i).hom ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))) =
            (φ i).hom ≫
              eqToHom (congrArg (fun U : AlgSpace => U.obj) hx.symm) :=
          (congrArg (· ≫ ((φ i).hom ≫
              eqToHom (congrArg (fun U : AlgSpace => U.obj)
                (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))))
            (eqToHom_refl _
              ((congrArg (fun U : AlgSpace => U.obj) (hWi i).symm).trans
                ((congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm)).trans
                  (congrArg (fun U : AlgSpace => U.obj)
                    (congrArg Comma.left
                      (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))))))).trans
            ((CategoryTheory.Category.id_comp _).trans
              (congrArg _ (congrArg eqToHom (rfl :
                congrArg (fun U : AlgSpace => U.obj)
                    (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)) =
                  congrArg (fun U : AlgSpace => U.obj) hx.symm))))
        have push1 : (eqToHom (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm) ≫
              ((eqToHom (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i))) ≫
                φ i) ≫
              eqToHom (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))).hom =
            eqToHom (congrArg (fun U : AlgSpace => U.obj)
                (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq (W i)).symm)) ≫
              ((eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i)))) ≫
                  (φ i).hom) ≫
                eqToHom (congrArg (fun U : AlgSpace => U.obj)
                  (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))) := by
          simp only [W, comp_hom, eqh]
        exact (comp_hom _ _).trans
          ((congrArg (· ≫ (eqToHom (congrArg Comma.left
                (SimplicialSpaceEtaleSite.obj_eq (W i)).symm) ≫
              ((eqToHom (congrArg Comma.left
                  (SimplicialSpaceEtaleSite.obj_mk (commaW i) (hcomp i))) ≫
                φ i) ≫
              eqToHom (congrArg Comma.left (SimplicialSpaceEtaleSite.obj_eq V)))).hom)
            (eqh (hWi i).symm)).trans
          ((congrArg (eqToHom (congrArg (fun U : AlgSpace => U.obj) (hWi i).symm) ≫ ·)
            push1).trans (stepA.trans (stepB.trans (stepC.trans stepD)))))
      )
    have e1 : (eqToHom (hWi i).symm).hom ≫ (SimplicialSpaceEtaleSite.source.map (g i)).hom =
        (φ i).hom ≫ (eqToHom hx.symm).hom :=
      congrArg (fun f : AlgSpace.ofScheme.obj (Sch.affineCover.X i) ⟶
        SimplicialSpaceEtaleSite.source.obj V => f.hom) hkey
    have hid : (eqToHom hx).hom ≫ (eqToHom hx.symm).hom =
        𝟙 ((SimplicialSpaceEtaleSite.source.obj V).obj) :=
      congrArg (fun f : SimplicialSpaceEtaleSite.source.obj V ⟶
        SimplicialSpaceEtaleSite.source.obj V => f.hom)
        (show eqToHom hx ≫ eqToHom hx.symm = 𝟙 _ by simp [eqToHom_trans])
    have hmapid : ∀ {F : SchemePresheaf.{u}} (z : Points F), Points.map (𝟙 F) z = z := by
      intro F z
      induction z using Points.ind with
      | mk a => simp [Points.map_mk]
    calc Points.map (SimplicialSpaceEtaleSite.source.map (g i)).hom
          (Points.map (eqToHom (hWi i).symm).hom y)
        = Points.map ((eqToHom (hWi i).symm).hom ≫
            (SimplicialSpaceEtaleSite.source.map (g i)).hom) y :=
          (pointsMap_comp _ _ _).symm
      _ = Points.map ((φ i).hom ≫ (eqToHom hx.symm).hom) y :=
          congrArg (fun q : (AlgSpace.ofScheme.obj (Sch.affineCover.X i)).obj ⟶
            (SimplicialSpaceEtaleSite.source.obj V).obj => Points.map q y) e1
      _ = Points.map (eqToHom hx.symm).hom (Points.map (φ i).hom y) :=
          pointsMap_comp _ _ _
      _ = Points.map (eqToHom hx.symm).hom (Points.map (eqToHom hx).hom x) :=
          congrArg _ ((congrArg (fun q : (AlgSpace.ofScheme.obj
            (Sch.affineCover.X i)).obj ⟶ S₀.obj => Points.map q y) hφhom).trans hy)
      _ = Points.map ((eqToHom hx).hom ≫ (eqToHom hx.symm).hom) x :=
          (pointsMap_comp _ _ _).symm
      _ = Points.map (𝟙 _) x :=
          congrArg (fun q : (SimplicialSpaceEtaleSite.source.obj V).obj ⟶
            (SimplicialSpaceEtaleSite.source.obj V).obj => Points.map q x) hid
      _ = x := hmapid x

end HodgeAtoms.Stack
