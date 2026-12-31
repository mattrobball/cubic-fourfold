module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Maps from the charts of an étale cover into an algebraic space, agreeing whenever two
chart objects have isomorphic images in `X`, descend to `X`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_family_descent"]
theorem glue_wellNighAffine_coarseSpaces_familyDescent (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hLift : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (J : Type u) (U : J → Scheme.{u}) (idx : J → I) (φ : ∀ j, U j ⟶ T),
        (∀ j, Etale (φ j)) ∧
        (∀ t : T, ∃ j, ∃ p : U j, φ j p = t) ∧
        (∀ j, ∃ z : (W (idx j)).toSchPseudofunctor.obj ⟨op (U j)⟩,
          Nonempty (((f (idx j)).app ⟨op (U j)⟩).toFunctor.obj z ≅
            (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj x)))
    (A : AlgSpace.{u})
    (ψ : ∀ i, StackInGroupoids.Hom (W i) (ofAlgSpace A))
    (hAgree : ∀ (i j : I) (T : Scheme.{u})
        (z : (W i).toSchPseudofunctor.obj ⟨op T⟩)
        (z' : (W j).toSchPseudofunctor.obj ⟨op T⟩)
        (_e : ((f i).app ⟨op T⟩).toFunctor.obj z ≅
          ((f j).app ⟨op T⟩).toFunctor.obj z'),
        pt A.obj (((ψ i).app ⟨op T⟩).toFunctor.obj z) =
          pt A.obj (((ψ j).app ⟨op T⟩).toFunctor.obj z')) :
    ∃ k : StackInGroupoids.Hom X (ofAlgSpace A),
      ∀ i,
        letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace A)) :=
          Pseudofunctor.StrongTrans.homCategory
        Nonempty ((f i).vcomp k ≅ ψ i) := by
  classical
  -- Pulling back an object of the stack of `A` restricts its underlying point.
  have psiPull : ∀ (i : I) {T T' : Scheme.{u}} (p : T' ⟶ T)
      (z : (W i).toSchPseudofunctor.obj ⟨op T⟩),
      pt A.obj (((ψ i).app ⟨op T'⟩).toFunctor.obj
        (((W i).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z)) =
        A.obj.map p.op (pt A.obj (((ψ i).app ⟨op T⟩).toFunctor.obj z)) := by
    intro i T T' p z
    have h : pt A.obj (((ψ i).app ⟨op T'⟩).toFunctor.obj
        (((W i).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z)) =
        pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          (((ψ i).app ⟨op T⟩).toFunctor.obj z)) :=
      hom_eq A.obj ((ψ i).naturalityObjIso p.op.toLoc z).hom
    exact h.trans (pt_map (F := A.obj) (g := p)
      (M := ((ψ i).app ⟨op T⟩).toFunctor.obj z))
  -- Any two local lifts, of possibly isomorphic objects of `X`, compared over a common
  -- refinement, give the same point of `A`.
  have KEYE : ∀ (T : Scheme.{u}) (x y : X.toSchPseudofunctor.obj ⟨op T⟩) (i i₀ : I)
      (U U₀ : Scheme.{u}) (u : U ⟶ T) (u₀ : U₀ ⟶ T) (Z : Scheme.{u})
      (p₁ : Z ⟶ U) (p₂ : Z ⟶ U₀), p₁ ≫ u = p₂ ≫ u₀ →
      ∀ (z : (W i).toSchPseudofunctor.obj ⟨op U⟩) (z₀ : (W i₀).toSchPseudofunctor.obj ⟨op U₀⟩),
      (((f i).app ⟨op U⟩).toFunctor.obj z ≅
          (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj x) →
      (((f i₀).app ⟨op U₀⟩).toFunctor.obj z₀ ≅
          (X.toSchPseudofunctor.map u₀.op.toLoc).toFunctor.obj y) →
      ∀ (exy : x ≅ y),
      A.obj.map p₁.op (pt A.obj (((ψ i).app ⟨op U⟩).toFunctor.obj z)) =
        A.obj.map p₂.op (pt A.obj (((ψ i₀).app ⟨op U₀⟩).toFunctor.obj z₀)) := by
    intro T x y i i₀ U U₀ u u₀ Z p₁ p₂ hp z z₀ e e₀ exy
    have h1 := psiPull i p₁ z
    have h2 := psiPull i₀ p₂ z₀
    have chain : ((f i).app ⟨op Z⟩).toFunctor.obj
        (((W i).toSchPseudofunctor.map p₁.op.toLoc).toFunctor.obj z) ≅
        ((f i₀).app ⟨op Z⟩).toFunctor.obj
        (((W i₀).toSchPseudofunctor.map p₂.op.toLoc).toFunctor.obj z₀) := by
      refine (f i).naturalityObjIso p₁.op.toLoc z ≪≫ ?_ ≪≫
        ((f i₀).naturalityObjIso p₂.op.toLoc z₀).symm
      refine Functor.mapIso ((X.toSchPseudofunctor.map p₁.op.toLoc).toFunctor) e ≪≫ ?_ ≪≫
        (Functor.mapIso ((X.toSchPseudofunctor.map p₂.op.toLoc).toFunctor) e₀).symm
      have hmap : u.op.toLoc ≫ p₁.op.toLoc = u₀.op.toLoc ≫ p₂.op.toLoc := by
        rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp, hp]
      refine ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp u.op.toLoc p₁.op.toLoc)).app x).symm ≪≫
        ?_ ≪≫ (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp u₀.op.toLoc p₂.op.toLoc)).app y
      refine Functor.mapIso ((X.toSchPseudofunctor.map (u.op.toLoc ≫ p₁.op.toLoc)).toFunctor) exy ≪≫ ?_
      rw [hmap]
    have h3 := hAgree i i₀ Z _ _ chain
    rw [← h1, ← h2]
    exact h3
  -- The fppf-sheaf property of the presheaf of points of `A`.
  have hSheafA : Presieve.IsSheaf Scheme.fppfTopology A.obj :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology A.obj).1 A.property.isSheaf
  -- An étale family of schemes, jointly surjective on points, is an fppf covering presieve,
  -- and sections of the algebraic space `A` amalgamate uniquely along it.
  have famSheaf : ∀ {T : Scheme.{u}} {J : Type u} {U : J → Scheme.{u}} (φ : ∀ j, U j ⟶ T),
      (∀ j, Etale (φ j)) → (∀ t : T, ∃ j, ∃ p : U j, φ j p = t) →
      (Presieve.ofArrows U φ).IsSheafFor A.obj := by
    intro T J U φ hEt hCov
    have hMem : Presieve.ofArrows U φ ∈
        Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T :=
      (Scheme.ofArrows_mem_precoverage_iff _).2
        ⟨hCov, fun j => ⟨(Etale.iff_flat_and_formallyUnramified).1 (hEt j) |>.1,
          (Etale.iff_flat_and_formallyUnramified).1 (hEt j) |>.2.2⟩⟩
    exact hSheafA.isSheafFor_of_mem_precoverage hMem
  -- Every object of `X` has a unique glued point of `A` compatible with every local lift.
  have glueEx : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃! q : A.obj.obj (op T), ∀ (i : I) (U₀ : Scheme.{u}) (u : U₀ ⟶ T)
        (z : (W i).toSchPseudofunctor.obj ⟨op U₀⟩),
        (((f i).app ⟨op U₀⟩).toFunctor.obj z ≅
          (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj x) →
        A.obj.map u.op q = pt A.obj (((ψ i).app ⟨op U₀⟩).toFunctor.obj z) := by
    intro T x
    obtain ⟨J, U, idx, φ, hEtFam, hCovFam, hLiftFam⟩ := hLift T x
    choose zFam hne using hLiftFam
    let eFam : ∀ j, (((f (idx j)).app ⟨op (U j)⟩).toFunctor.obj (zFam j) ≅
        (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj x) :=
      fun j => (hne j).some
    set sFam : ∀ j, A.obj.obj (op (U j)) := fun j =>
      pt A.obj (((ψ (idx j)).app ⟨op (U j)⟩).toFunctor.obj (zFam j)) with hsFam
    have hcomp : Presieve.Arrows.Compatible (P := A.obj) (π := φ) sFam := fun i j Z gi gj h =>
      KEYE T x x (idx i) (idx j) (U i) (U j) (φ i) (φ j) Z gi gj h (zFam i) (zFam j)
        (eFam i) (eFam j) (Iso.refl x)
    have hSF := famSheaf φ hEtFam hCovFam
    obtain ⟨q, hqAmal, hqUniq⟩ := hSF hcomp.familyOfElements
      hcomp.familyOfElements_compatible
    have hq : ∀ j, A.obj.map (φ j).op q = sFam j := fun j =>
      ((Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj) (π := φ)
        (x := hcomp.familyOfElements) (t := q)).1 hqAmal j).trans
        (hcomp.familyOfElements_ofArrows_mk j)
    refine ⟨q, ?_, ?_⟩
    · -- any single local lift gives the same point of `A`
      intro i U₀ u z e
      have hEt' : ∀ j, Etale (Limits.pullback.fst u (φ j)) := fun j => inferInstance
      have hCov' : ∀ t : U₀, ∃ j, ∃ p : ↑(Limits.pullback u (φ j)), Limits.pullback.fst u (φ j) p = t := by
        intro t
        obtain ⟨j, p, hp⟩ := hCovFam (u t)
        obtain ⟨z', hz'1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := φ j) t p hp.symm
        exact ⟨j, z', hz'1⟩
      have hSF' := famSheaf (fun j => Limits.pullback.fst u (φ j)) hEt' hCov'
      set s'Fam : ∀ j, A.obj.obj (op (Limits.pullback u (φ j))) := fun j =>
        A.obj.map (Limits.pullback.snd u (φ j)).op (sFam j) with hs'Fam
      have hcomp' : Presieve.Arrows.Compatible (P := A.obj)
          (π := fun j => Limits.pullback.fst u (φ j)) s'Fam := by
        intro i j Z gi gj h
        dsimp only at h
        have e1 : A.obj.map gi.op (s'Fam i) =
            A.obj.map (gi ≫ Limits.pullback.snd u (φ i)).op (sFam i) := by
          rw [hs'Fam, ← Functor.map_comp_apply, ← op_comp]
        have e2 : A.obj.map gj.op (s'Fam j) =
            A.obj.map (gj ≫ Limits.pullback.snd u (φ j)).op (sFam j) := by
          rw [hs'Fam, ← Functor.map_comp_apply, ← op_comp]
        rw [e1, e2]
        exact hcomp i j Z (gi ≫ Limits.pullback.snd u (φ i)) (gj ≫ Limits.pullback.snd u (φ j)) (by
          calc (gi ≫ Limits.pullback.snd u (φ i)) ≫ φ i
              = gi ≫ Limits.pullback.snd u (φ i) ≫ φ i := by rw [Category.assoc]
            _ = gi ≫ Limits.pullback.fst u (φ i) ≫ u := by rw [← Limits.pullback.condition]
            _ = (gi ≫ Limits.pullback.fst u (φ i)) ≫ u := by rw [← Category.assoc]
            _ = (gj ≫ Limits.pullback.fst u (φ j)) ≫ u := by rw [h]
            _ = gj ≫ Limits.pullback.fst u (φ j) ≫ u := by rw [Category.assoc]
            _ = gj ≫ Limits.pullback.snd u (φ j) ≫ φ j := by rw [Limits.pullback.condition]
            _ = (gj ≫ Limits.pullback.snd u (φ j)) ≫ φ j := by rw [← Category.assoc])
      obtain ⟨q', hq'Amal, hq'Uniq⟩ := hSF' hcomp'.familyOfElements
        hcomp'.familyOfElements_compatible
      have hq'1 : ∀ j, A.obj.map (Limits.pullback.fst u (φ j)).op (A.obj.map u.op q) = s'Fam j := by
        intro j
        rw [← Functor.map_comp_apply, ← op_comp, Limits.pullback.condition, op_comp,
          Functor.map_comp_apply, hq]
      have hq'2 : ∀ j, A.obj.map (Limits.pullback.fst u (φ j)).op
          (pt A.obj (((ψ i).app ⟨op U₀⟩).toFunctor.obj z)) = s'Fam j := fun j =>
        KEYE T x x i (idx j) U₀ (U j) u (φ j) (Limits.pullback u (φ j)) (Limits.pullback.fst u (φ j))
          (Limits.pullback.snd u (φ j)) (Limits.pullback.condition) z (zFam j) e (eFam j) (Iso.refl x)
      have hAmal₁ : hcomp'.familyOfElements.IsAmalgamation (A.obj.map u.op q) :=
        (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj)
          (π := fun j => Limits.pullback.fst u (φ j)) (x := hcomp'.familyOfElements)
          (t := A.obj.map u.op q)).2 fun j =>
          (hq'1 j).trans (hcomp'.familyOfElements_ofArrows_mk j).symm
      have hAmal₂ : hcomp'.familyOfElements.IsAmalgamation
          (pt A.obj (((ψ i).app ⟨op U₀⟩).toFunctor.obj z)) :=
        (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj)
          (π := fun j => Limits.pullback.fst u (φ j)) (x := hcomp'.familyOfElements)
          (t := pt A.obj (((ψ i).app ⟨op U₀⟩).toFunctor.obj z))).2 fun j =>
          (hq'2 j).trans (hcomp'.familyOfElements_ofArrows_mk j).symm
      have h1 := hq'Uniq _ hAmal₁
      have h2 := hq'Uniq _ hAmal₂
      exact h1.trans h2.symm
    · intro y hy
      have hAmal : hcomp.familyOfElements.IsAmalgamation y :=
        (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj) (π := φ)
          (x := hcomp.familyOfElements) (t := y)).2 fun j =>
          (hy (idx j) (U j) (φ j) (zFam j) (eFam j)).trans
            (hcomp.familyOfElements_ofArrows_mk j).symm
      exact hqUniq y hAmal
  -- The glued point of an object of `X`.
  let kpt : ∀ (T : Scheme.{u}) (_ : X.toSchPseudofunctor.obj ⟨op T⟩), A.obj.obj (op T) :=
    fun T x => Classical.choose (glueEx T x)
  have char : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩) (i : I) (U : Scheme.{u})
      (u : U ⟶ T) (z : (W i).toSchPseudofunctor.obj ⟨op U⟩),
      (((f i).app ⟨op U⟩).toFunctor.obj z ≅
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj x) →
      A.obj.map u.op (kpt T x) = pt A.obj (((ψ i).app ⟨op U⟩).toFunctor.obj z) :=
    fun T x i U u z e => (Classical.choose_spec (glueEx T x)).1 i U u z e
  -- The glued point only depends on the isomorphism class of the object.
  have kpt_iso (T : Scheme.{u}) (x y : X.toSchPseudofunctor.obj ⟨op T⟩) (e : x ≅ y) :
      kpt T x = kpt T y := by
    obtain ⟨J, U, idx, φ, hEtFam, hCovFam, hLiftFam⟩ := hLift T x
    choose zFam hne using hLiftFam
    let eFam : ∀ j, (((f (idx j)).app ⟨op (U j)⟩).toFunctor.obj (zFam j) ≅
        (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj x) :=
      fun j => (hne j).some
    set sFam : ∀ j, A.obj.obj (op (U j)) := fun j =>
      pt A.obj (((ψ (idx j)).app ⟨op (U j)⟩).toFunctor.obj (zFam j)) with hsFam
    have h1 : ∀ j, A.obj.map (φ j).op (kpt T x) = sFam j :=
      fun j => char T x (idx j) (U j) (φ j) (zFam j) (eFam j)
    have h2 : ∀ j, A.obj.map (φ j).op (kpt T y) = sFam j := fun j =>
      char T y (idx j) (U j) (φ j) (zFam j)
        ((eFam j).trans (Functor.mapIso ((X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor) e))
    have hcomp : Presieve.Arrows.Compatible (P := A.obj) (π := φ) sFam := fun i j Z gi gj h =>
      KEYE T x x (idx i) (idx j) (U i) (U j) (φ i) (φ j) Z gi gj h (zFam i) (zFam j)
        (eFam i) (eFam j) (Iso.refl x)
    obtain ⟨q₀, -, hq₀Uniq⟩ := (famSheaf φ hEtFam hCovFam) hcomp.familyOfElements
      hcomp.familyOfElements_compatible
    have hAmal₁ : hcomp.familyOfElements.IsAmalgamation (kpt T x) :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj) (π := φ)
        (x := hcomp.familyOfElements) (t := kpt T x)).2 fun j =>
        (h1 j).trans (hcomp.familyOfElements_ofArrows_mk j).symm
    have hAmal₂ : hcomp.familyOfElements.IsAmalgamation (kpt T y) :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj) (π := φ)
        (x := hcomp.familyOfElements) (t := kpt T y)).2 fun j =>
        (h2 j).trans (hcomp.familyOfElements_ofArrows_mk j).symm
    have hx₁ := hq₀Uniq _ hAmal₁
    have hx₂ := hq₀Uniq _ hAmal₂
    exact hx₁.trans hx₂.symm
  -- The glued point commutes with pullback along morphisms of schemes.
  have kpt_natural (T T' : Scheme.{u}) (g : T' ⟶ T)
      (x : X.toSchPseudofunctor.obj ⟨op T⟩) :
      A.obj.map g.op (kpt T x) =
        kpt T' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) := by
    obtain ⟨J, U, idx, φ, hEtFam, hCovFam, hLiftFam⟩ := hLift T'
      ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)
    choose zFam hne using hLiftFam
    let eFam : ∀ j, (((f (idx j)).app ⟨op (U j)⟩).toFunctor.obj (zFam j) ≅
        (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) :=
      fun j => (hne j).some
    set sFam : ∀ j, A.obj.obj (op (U j)) := fun j =>
      pt A.obj (((ψ (idx j)).app ⟨op (U j)⟩).toFunctor.obj (zFam j)) with hsFam
    have he'' : ∀ j, (((f (idx j)).app ⟨op (U j)⟩).toFunctor.obj (zFam j) ≅
        (X.toSchPseudofunctor.map (φ j ≫ g).op.toLoc).toFunctor.obj x) := fun j =>
      (eFam j).trans
        ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g.op.toLoc (φ j).op.toLoc)).app x).symm
    have h1 : ∀ j, A.obj.map (φ j).op
        (kpt T' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) = sFam j :=
      fun j => char T' _ (idx j) (U j) (φ j) (zFam j) (eFam j)
    have h2 : ∀ j, A.obj.map (φ j).op (A.obj.map g.op (kpt T x)) = sFam j := fun j => by
      rw [← Functor.map_comp_apply, ← op_comp]
      exact char T x (idx j) (U j) (φ j ≫ g) (zFam j) (he'' j)
    have hcomp : Presieve.Arrows.Compatible (P := A.obj) (π := φ) sFam := fun i j Z gi gj h =>
      KEYE T' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)
        ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) (idx i) (idx j) (U i) (U j)
        (φ i) (φ j) Z gi gj h (zFam i) (zFam j) (eFam i) (eFam j) (Iso.refl _)
    obtain ⟨q₀, -, hq₀Uniq⟩ := (famSheaf φ hEtFam hCovFam) hcomp.familyOfElements
      hcomp.familyOfElements_compatible
    have hAmal₁ : hcomp.familyOfElements.IsAmalgamation (A.obj.map g.op (kpt T x)) :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj) (π := φ)
        (x := hcomp.familyOfElements) (t := A.obj.map g.op (kpt T x))).2 fun j =>
        (h2 j).trans (hcomp.familyOfElements_ofArrows_mk j).symm
    have hAmal₂ : hcomp.familyOfElements.IsAmalgamation
        (kpt T' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := A.obj) (π := φ)
        (x := hcomp.familyOfElements)
        (t := kpt T' ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x))).2 fun j =>
        (h1 j).trans (hcomp.familyOfElements_ofArrows_mk j).symm
    have hx₁ := hq₀Uniq _ hAmal₁
    have hx₂ := hq₀Uniq _ hAmal₂
    exact hx₁.trans hx₂.symm
  let k : StackInGroupoids.Hom X (ofAlgSpace A) :=
    { app := fun a => Functor.toCatHom
        { obj := fun M => ⟨⟨kpt a.as.unop M⟩⟩
          map := fun {M N} φ => homOfEq A.obj (kpt_iso a.as.unop M N (asIso φ))
          map_id := fun M => Subsingleton.elim _ _
          map_comp := fun φ φ' => Subsingleton.elim _ _ }
      naturality := fun g => Cat.Hom.isoMk (NatIso.ofComponents
        (fun M => Pseudofunctor.ofPresheaf.isoMk (kpt_natural _ _ _ _).symm)
        (fun φ => Subsingleton.elim _ _))
      naturality_naturality := fun {_a b _f _g} _η => by
        ext z
        have hd : IsDiscrete ((ofAlgSpace A).toSchPseudofunctor.obj b) :=
          StackInGroupoids.isDiscrete_ofSheaf_obj _ _
        exact Subsingleton.elim _ _
      naturality_id := fun a => by
        ext z
        have hd : IsDiscrete ((ofAlgSpace A).toSchPseudofunctor.obj a) :=
          StackInGroupoids.isDiscrete_ofSheaf_obj _ _
        exact Subsingleton.elim _ _
      naturality_comp := fun {_a _b c} _f _g => by
        ext z
        have hd : IsDiscrete ((ofAlgSpace A).toSchPseudofunctor.obj c) :=
          StackInGroupoids.isDiscrete_ofSheaf_obj _ _
        exact Subsingleton.elim _ _ }
  refine ⟨k, fun i => ?iso⟩
  -- For each chart the composite `f i` followed by `k` is isomorphic to `ψ i`.
  have hId : ∀ (T : Scheme.{u}) (z : (W i).toSchPseudofunctor.obj ⟨op T⟩),
      kpt T (((f i).app ⟨op T⟩).toFunctor.obj z) =
        pt A.obj (((ψ i).app ⟨op T⟩).toFunctor.obj z) := by
    intro T z
    have e0 : ((f i).app ⟨op T⟩).toFunctor.obj z ≅
        (X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj
          (((f i).app ⟨op T⟩).toFunctor.obj z) :=
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op T⟩)).app
        (((f i).app ⟨op T⟩).toFunctor.obj z)).symm
    have hc := char T _ i T (𝟙 T) z e0
    rwa [op_id, Functor.map_id_apply] at hc
  exact ⟨Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk (NatIso.ofComponents
    (fun z => Pseudofunctor.ofPresheaf.isoMk (X := a.as)
      (show Pseudofunctor.ofPresheaf.objEquiv a.as _ =
        Pseudofunctor.ofPresheaf.objEquiv a.as _ from hId a.as.unop z))
    (fun φ => by
      have hd : IsDiscrete
          ((Pseudofunctor.toOplax (ofAlgSpace A).toSchPseudofunctor).obj a) :=
        StackInGroupoids.isDiscrete_ofSheaf_obj _ _
      exact Subsingleton.elim _ _)))
    (fun {a b} _g => by
      ext z
      exact Discrete.hom_eq)⟩

end HodgeAtoms.Stack
