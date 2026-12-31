module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_obj
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidalKFlat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_square_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_tensor_summands

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

open Stacks.Cohomology.DerivedPullbackTensor in
attribute [local instance] monoidalModules monoidalPreadditiveModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal

attribute [local instance] Stacks.SheafOfModules.Tensor.sheafTensor_additive
  Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive
  TauCeti.SheafOfModules.monoidalPreadditive
  schemeULiftModuleEquiv_functor_additive

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- Cancelling a comparison map and its inverse in a square of comparison maps. -/
theorem comp_cancel_of_comp_eq {C : Type*} [Category C] {A P Q T V W : C}
    {g : A ⟶ P} {q : P ⟶ T} {eδ : T ⟶ V} {eμ : V ⟶ T} {c : A ⟶ Q} {m : Q ⟶ V} {k : T ⟶ W}
    (h : g ≫ q ≫ eδ = c ≫ m) (h2 : eδ ≫ eμ = 𝟙 T) :
    c ≫ (m ≫ eμ) ≫ k = g ≫ q ≫ k := by
  have h3 := congrArg (fun a => a ≫ eμ ≫ k) h
  simp only [Category.assoc, reassoc_of% h2] at h3
  simp only [Category.assoc]
  exact h3.symm

/-- A map of sheaf total complexes into the lifted total complex, on one summand. -/
theorem ι_mapBifunctorMap_zariskiULiftTotalIso (T : Scheme.{u})
    (K M : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ)
    {A B : CochainComplex (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules
      (schemeULift T).toRingedSpace) ℤ}
    (a : A ⟶ ((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (b : B ⟶ ((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
    {W : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ}
    (m : K ⊗ M ⟶ W) (p q n : ℤ) (h : p + q = n) :
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift T).sheaf
    letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
      u + 1, u + 1} (schemeULift T).sheaf N
    HomologicalComplex.ιTensorObj A B p q n h ≫
        (HomologicalComplex.mapBifunctorMap (C₁ := SheafOfModules
            (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift T).sheaf))
            (C₂ := SheafOfModules
            (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift T).sheaf)) a b (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf) (ComplexShape.up ℤ) ≫
          (zariskiULiftTotalIso T K M).inv ≫
          ((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map m).f n =
      ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf).map (a.f p)).app _ ≫ ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf).obj _).map (b.f q)) ≫
          (schemeULiftModuleTensorIso T (K.X p) (M.X q)).inv) ≫
        (schemeULiftModuleEquiv T).functor.map
          (HomologicalComplex.ιTensorObj K M p q n h ≫ m.f n) := by
  letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
    (schemeULift T).sheaf
  letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
    u + 1, u + 1} (schemeULift T).sheaf N
  have ht : HomologicalComplex.ιTensorObj A B p q n h ≫
        (HomologicalComplex.mapBifunctorMap (C₁ := SheafOfModules
            (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift T).sheaf))
            (C₂ := SheafOfModules
            (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift T).sheaf)) a b (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf) (ComplexShape.up ℤ)).f n =
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf).map (a.f p)).app _ ≫ ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf).obj _).map (b.f q) ≫
        HomologicalComplex.ιMapBifunctor
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
          (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
        (schemeULift T).sheaf) (ComplexShape.up ℤ) p q n h :=
    HomologicalComplex.ι_mapBifunctorMap _ _ _ _ _ _ _ _
  have hi := ι_zariskiULiftTotalIso_inv T K M p q n h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  erw [reassoc_of% ht, reassoc_of% hi]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact ((schemeULiftModuleEquiv T).functor.map_comp _ _).symm

/-- The termwise module pullback of the lifted total complex, on one summand. -/
theorem comparison_ι_mu_zariskiULiftTotalIso (S : Scheme.{u})
    {Y : AlgebraicGeometry.RingedSpace.{u + 1, u + 1}} (g : Y ⟶ (schemeULift S).toRingedSpace)
    (K M : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    [(Stacks.StacksDraft.KFlat.modulePullback g).PreservesZeroMorphisms]
    {Z : CochainComplex (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ}
    (k : ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K ⊗ M)) ⟶ Z)
    (p q n : ℤ) (h : p + q = n) :
    let eS := (schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)
    let G := (Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)
    (Stacks.RingedSpace.comparisonNatTrans g).app
          ((schemeULiftModuleEquiv S).functor.obj (K.X p),
            (schemeULiftModuleEquiv S).functor.obj (M.X q)) ≫
        HomologicalComplex.ιTensorObj (G.obj (eS.obj K)) (G.obj (eS.obj M)) p q n h ≫
        (Functor.LaxMonoidal.μ G (eS.obj K) (eS.obj M) ≫
          G.map (zariskiULiftTotalIso S K M).inv ≫ k).f n =
      (Stacks.StacksDraft.KFlat.modulePullback g).map
          ((schemeULiftModuleTensorIso S (K.X p) (M.X q)).inv ≫
            (schemeULiftModuleEquiv S).functor.map
              (HomologicalComplex.ιTensorObj K M p q n h)) ≫
        k.f n := by
  intro eS G
  have hsum := pullbackComplex_mu_summand g (eS.obj K) (eS.obj M) p q n h
  have hi := ι_zariskiULiftTotalIso_inv S K M p q n h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  erw [reassoc_of% hsum]
  refine ((Stacks.StacksDraft.KFlat.modulePullback g).map_comp_assoc _ _ _).symm.trans ?_
  erw [hi]

/-- Moving a square of comparison maps across three inverse pairs. -/
theorem comp_eq_of_inverse_pairs {C : Type*} [Category C] {X0 X1 X2 Y X3 X4 : C}
    {g : X0 ⟶ X1} {ginv : X1 ⟶ X0} {δ : X1 ⟶ X2} {μ : X2 ⟶ X1} {m₁ : X2 ⟶ Y} {m₂ : Y ⟶ X3}
    {e : X3 ⟶ X4} {d : X4 ⟶ X3} {c : X0 ⟶ X4} (hμ : m₁ ≫ m₂ ≫ e = μ ≫ ginv ≫ c)
    (hg : g ≫ ginv = 𝟙 X0) (hδμ : δ ≫ μ = 𝟙 X1) (hed : e ≫ d = 𝟙 X3) :
    c ≫ d = g ≫ δ ≫ m₁ ≫ m₂ := by
  have h := congrArg (fun k => g ≫ δ ≫ k ≫ d) hμ
  simp only [Category.assoc, hed, Category.comp_id, reassoc_of% hδμ, reassoc_of% hg] at h
  exact h.symm

/-- A square relating the tensor comparisons of two pullbacks of complexes, checked on summands. -/
theorem comp_delta_of_summands (S X : Scheme.{u})
    (g : (schemeULift X).toRingedSpace ⟶ (schemeULift S).toRingedSpace)
    [(Stacks.StacksDraft.KFlat.modulePullback g).PreservesZeroMorphisms]
    (P Q : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (PX QX R : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) ℤ)
    (a : ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶ ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj PX)
    (b : ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ⟶ ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj QX)
    (c : ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (P ⊗ Q)) ⟶ ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj R)
    (μF : PX ⊗ QX ⟶ R) (δF : R ⟶ PX ⊗ QX) (hinv : μF ≫ δF = 𝟙 _)
    (H : ∀ (p q n : ℤ) (h : p + q = n),
      (Stacks.RingedSpace.comparisonNatTrans g).app
            ((schemeULiftModuleEquiv S).functor.obj (P.X p),
              (schemeULiftModuleEquiv S).functor.obj (Q.X q)) ≫
          (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf).map (a.f p)).app _ ≫
              ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf).obj _).map (b.f q)) ≫
            (schemeULiftModuleTensorIso X (PX.X p) (QX.X q)).inv) ≫
          (schemeULiftModuleEquiv X).functor.map
            (HomologicalComplex.ιTensorObj PX QX p q n h ≫ μF.f n)) =
        (Stacks.StacksDraft.KFlat.modulePullback g).map
            ((schemeULiftModuleTensorIso S (P.X p) (Q.X q)).inv ≫
              (schemeULiftModuleEquiv S).functor.map
                (HomologicalComplex.ιTensorObj P Q p q n h)) ≫
          c.f n) :
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf
    letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
      u + 1, u + 1} (schemeULift X).sheaf N
    c ≫ ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map δF =
      ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map (zariskiULiftTotalIso S P Q).hom ≫
        Functor.OplaxMonoidal.δ ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ≫
        HomologicalComplex.mapBifunctorMap a b (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf) (ComplexShape.up ℤ) ≫
        (zariskiULiftTotalIso X PX QX).inv := by
  letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
    (schemeULift X).sheaf
  letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
    u + 1, u + 1} (schemeULift X).sheaf N
  have hμ : HomologicalComplex.mapBifunctorMap a b (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf) (ComplexShape.up ℤ) ≫
        (zariskiULiftTotalIso X PX QX).inv ≫ ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map μF =
      Functor.LaxMonoidal.μ ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ≫
        ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map (zariskiULiftTotalIso S P Q).inv ≫ c := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
    have hcmp : IsIso ((Stacks.RingedSpace.comparisonNatTrans g).app
        ((schemeULiftModuleEquiv S).functor.obj (P.X p),
          (schemeULiftModuleEquiv S).functor.obj (Q.X q))) :=
      inferInstanceAs (IsIso (Functor.OplaxMonoidal.δ
        (Stacks.StacksDraft.KFlat.modulePullback g)
        ((schemeULiftModuleEquiv S).functor.obj (P.X p))
        ((schemeULiftModuleEquiv S).functor.obj (Q.X q))))
    refine (cancel_epi ((Stacks.RingedSpace.comparisonNatTrans g).app
      ((schemeULiftModuleEquiv S).functor.obj (P.X p),
        (schemeULiftModuleEquiv S).functor.obj (Q.X q)))).mp ?_
    exact (congrArg (_ ≫ ·) (ι_mapBifunctorMap_zariskiULiftTotalIso X PX QX a b μF p q n h)).trans
      ((H p q n h).trans (comparison_ι_mu_zariskiULiftTotalIso S g P Q c p q n h).symm)
  have hinv' : ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map μF ≫ ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map δF = 𝟙 _ :=
    ((((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _).symm.trans (congrArg ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map hinv)).trans (((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map_id _)
  exact comp_eq_of_inverse_pairs hμ
    (((((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _).symm.trans
      (congrArg ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map (zariskiULiftTotalIso S P Q).hom_inv_id)).trans (((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map_id _))
    (Functor.Monoidal.δ_μ ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)) _ _) hinv'

/-- The square of `comp_delta_of_summands` for a natural comparison of the two pullbacks. -/
theorem app_comp_delta_of_summands (S X : Scheme.{u})
    (g : (schemeULift X).toRingedSpace ⟶ (schemeULift S).toRingedSpace)
    [(Stacks.StacksDraft.KFlat.modulePullback g).PreservesZeroMorphisms]
    [(Stacks.RingedSpaceModuleAdjunction.modulePullback g).PreservesZeroMorphisms]
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) [M.Additive]
    (τ : (schemeULiftModuleEquiv S).functor ⋙ Stacks.RingedSpaceModuleAdjunction.modulePullback g ≅
      M ⋙ (schemeULiftModuleEquiv X).functor)
    (P Q : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (μF : (M.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⊗ (M.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q ⟶ (M.mapHomologicalComplex (ComplexShape.up ℤ)).obj (P ⊗ Q))
    (δF : (M.mapHomologicalComplex (ComplexShape.up ℤ)).obj (P ⊗ Q) ⟶ (M.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⊗ (M.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q)
    (hinv : μF ≫ δF = 𝟙 _)
    (H : ∀ (p q n : ℤ) (h : p + q = n),
      (Stacks.RingedSpace.comparisonNatTrans g).app
            ((schemeULiftModuleEquiv S).functor.obj (P.X p),
              (schemeULiftModuleEquiv S).functor.obj (Q.X q)) ≫
          (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf).map (τ.hom.app (P.X p))).app _ ≫
              ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf).obj _).map (τ.hom.app (Q.X q))) ≫
            (schemeULiftModuleTensorIso X (M.obj (P.X p)) (M.obj (Q.X q))).inv) ≫
          (schemeULiftModuleEquiv X).functor.map
            (HomologicalComplex.ιTensorObj ((M.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ((M.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) p q n h ≫ μF.f n)) =
        (Stacks.StacksDraft.KFlat.modulePullback g).map
            ((schemeULiftModuleTensorIso S (P.X p) (Q.X q)).inv ≫
              (schemeULiftModuleEquiv S).functor.map (HomologicalComplex.ιTensorObj P Q p q n h)) ≫
          τ.hom.app ((P ⊗ Q).X n)) :
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf
    letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
      u + 1, u + 1} (schemeULift X).sheaf N
    squareApp (G := Stacks.StacksDraft.KFlat.modulePullback g) (c := ComplexShape.up ℤ) τ.hom (P ⊗ Q) ≫ ((schemeULiftModuleEquiv X).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map δF =
      ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map (zariskiULiftTotalIso S P Q).hom ≫
        Functor.OplaxMonoidal.δ ((Stacks.StacksDraft.KFlat.modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ≫
        HomologicalComplex.mapBifunctorMap (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback g) (c := ComplexShape.up ℤ) τ.hom P)
          (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback g) (c := ComplexShape.up ℤ) τ.hom Q) (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift X).sheaf) (ComplexShape.up ℤ) ≫
        (zariskiULiftTotalIso X ((M.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ((M.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q)).inv := by
  refine comp_delta_of_summands S X g P Q ((M.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
    ((M.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q)
    ((M.mapHomologicalComplex (ComplexShape.up ℤ)).obj (P ⊗ Q))
    (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback g) (c := ComplexShape.up ℤ) τ.hom P)
    (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback g) (c := ComplexShape.up ℤ) τ.hom Q)
    (squareApp (G := Stacks.StacksDraft.KFlat.modulePullback g) (c := ComplexShape.up ℤ) τ.hom
      (P ⊗ Q)) μF δF hinv fun p q n h => ?_
  rw [squareApp_f, squareApp_f, squareApp_f]
  exact H p q n h

end HodgeAtoms.SchemeEtaleZariski

end
