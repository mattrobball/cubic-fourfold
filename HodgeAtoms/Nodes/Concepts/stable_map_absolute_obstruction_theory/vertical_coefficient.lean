module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.tensor_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

open Pretriangulated

set_option backward.isDefEq.respectTransparency false in
/-- Pull target transitivity to the universal curve and rotate. The first arrow
in the rotated triangle splits over every chart lifting to a splitting chart of
the target. The third term is identified with the shifted base coefficient. -/
theorem verticalCoefficientTriangle
    {U M Y B : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (hB : IsDeligneMumford B)
    (π : StackInGroupoids.Hom U M) (v : StackInGroupoids.Hom M B)
    (F : StackInGroupoids.Hom U Y) (p : StackInGroupoids.Hom Y B)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (F.vcomp p) (π.vcomp v))
    (L : D[B]) (K : D[M]) (k : K ≅ (dmStackDerivedPullback v hB hM).obj L)
    {A₀ B₀ : D[Y]} (a : (dmStackDerivedPullback p hB hY).obj L ⟶ A₀)
    (q : A₀ ⟶ B₀) (w : B₀ ⟶ ((dmStackDerivedPullback p hB hY).obj L)⟦(1 : ℤ)⟧)
    (ht : Triangle.mk a q w ∈ distTriang (D[Y]))
    {A B' : D[U]} (i : A ≅ (dmStackDerivedPullback F hY hU).obj A₀)
    (j : B' ≅ (dmStackDerivedPullback F hY hU).obj B₀) :
    let f := i.hom ≫ (dmStackDerivedPullback F hY hU).map q ≫ j.inv
    let J := (dmStackDerivedPullback π hM hU).obj (K⟦(1 : ℤ)⟧)
    (∃ (g : B' ⟶ J) (h : J ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang (D[U])) ∧
    ∀ {P T : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hT : IsDeligneMumford T)
      (r : StackInGroupoids.Hom P U) (t : StackInGroupoids.Hom T Y)
      (b : StackInGroupoids.Hom P T), (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) (r.vcomp F) (b.vcomp t)) →
      IsSplitEpi ((dmStackDerivedPullback t hY hT).map q) →
      IsSplitEpi ((dmStackDerivedPullback r hU hP).map f) := by
  intro f J
  constructor
  · obtain ⟨sF,tF⟩ := (dmStackDerivedPullback_isTriangulated_isLE F hY hU).1
    obtain ⟨sπ,_⟩ := (dmStackDerivedPullback_isTriangulated_isLE π hM hU).1
    let G := dmStackDerivedPullback F hY hU
    let z : (dmStackDerivedPullback π hM hU).obj K ≅
        G.obj ((dmStackDerivedPullback p hB hY).obj L) :=
      (dmStackDerivedPullback π hM hU).mapIso k ≪≫
        (dmDerivedPullbackCompIso v π hB hM hU).symm.app L ≪≫
        (dmEtaleDerivedTwoMorphism hB hU e).symm.app L ≪≫
        (dmDerivedPullbackCompIso p F hB hY hU).app L
    let l : J ≅ (G.obj ((dmStackDerivedPullback p hB hY).obj L))⟦(1 : ℤ)⟧ :=
      ((dmStackDerivedPullback π hM hU).commShiftIso (1 : ℤ)).app K ≪≫
        (shiftFunctor (D[U]) (1 : ℤ)).mapIso z
    have aY : ∀ n : ℤ, (shiftFunctor (D[Y]) n).Additive := fun n => by infer_instance
    have aU : ∀ n : ℤ, (shiftFunctor (D[U]) n).Additive := fun n => by infer_instance
    let rotT := (G.mapTriangle.obj (Triangle.mk a q w)).rotate
    have hd : rotT ∈ distTriang (D[U]) :=
      (rotate_distinguished_triangle _).mp (G.map_distinguished _ ht)
    refine ⟨j.hom ≫ rotT.mor₂ ≫ l.inv, l.hom ≫ rotT.mor₃ ≫ i.inv⟦(1 : ℤ)⟧',
      isomorphic_distinguished _ hd _ (Triangle.isoMk _ _ i j l ?_ ?_ ?_)⟩
    · change f ≫ j.hom = i.hom ≫ G.map q
      simp [f, G]
    · simp
    · simp
  · intro P T hP hT r t b c hs
    let d := (dmDerivedPullbackCompIso F r hY hU hP).symm ≪≫
      dmEtaleDerivedTwoMorphism hY hP c ≪≫ dmDerivedPullbackCompIso t b hY hT hP
    have aux {C D : Type 2} [Category.{1} C] [Category.{1} D] {G H : C ⥤ D}
        (d : G ≅ H) {X Y : C} (q : X ⟶ Y) (hs : IsSplitEpi (H.map q)) :
        IsSplitEpi (G.map q) := by
      have he : G.map q = d.hom.app X ≫ H.map q ≫ d.inv.app Y := by
        rw [← Category.assoc, ← d.hom.naturality, Category.assoc, d.hom_inv_id_app, Category.comp_id]
      rw [he]
      infer_instance
    have hbt : IsSplitEpi ((dmStackDerivedPullback b hT hP).map
        ((dmStackDerivedPullback t hY hT).map q)) := by infer_instance
    have hs' : IsSplitEpi ((dmStackDerivedPullback r hU hP).map
        ((dmStackDerivedPullback F hY hU).map q)) :=
      aux d q hbt
    dsimp only [f]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance

end HodgeAtoms.Stack
