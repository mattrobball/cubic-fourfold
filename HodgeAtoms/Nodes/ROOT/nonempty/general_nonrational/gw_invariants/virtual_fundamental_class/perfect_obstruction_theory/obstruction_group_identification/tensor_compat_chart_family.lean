module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.scheme_derived_tensor_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorComparison
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ProjectionFormula
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ProjectionMapAlongEquivalences
import HodgeAtoms.Nodes.«def».SchemeModulePullbackDerivation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleLocalSpace
import StacksFrontier.Homology.TotalComplexTransport
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.KFlatInBothVariables
import Mathlib.CategoryTheory.Monoidal.Functor
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.TotalTensorComplexAlongAComposite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorOnModels
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorMonoidalLift
import StacksFrontier.Algebra.Homology.MapBifunctorNatIso

public section

namespace HodgeAtoms.Stack

section
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod
private theorem tensorCompat_square {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (L S : C ⥤ D) [L.OplaxMonoidal]
    {TC : C × C ⥤ C} {TD : D × D ⥤ D}
    (νC : tensor C ⟶ TC) (νD : tensor D ⟶ TD) (τ : TC ⋙ S ⟶ S.prod S ⋙ TD) (c : S ⟶ L)
    {x y t w : C} {x' y' t' s w' w2 : D}
    (a : L.obj x ⟶ x') (b : L.obj y ⟶ y') [IsIso a] [IsIso b]
    (m : x ⊗ y ⟶ t) (u : t ⟶ w) (kY : w ⟶ TC.obj (x, y)) (hC : νC.app (x, y) = m ≫ u ≫ kY)
    (m' : x' ⊗ y' ⟶ s) (u' : s ⟶ w2) (kX : w2 ⟶ TD.obj (x', y'))
    (hD : νD.app (x', y') = m' ≫ u' ≫ kX)
    (at' : L.obj t ⟶ t') (e : t' ⟶ s)
    (hδ : Functor.OplaxMonoidal.δ L x y ≫ (a ⊗ₘ b) ≫ m' = L.map m ≫ at' ≫ e)
    (sw : S.obj w ⟶ w') (v : t' ⟶ w') (hs : S.map u ≫ sw = c.app t ≫ at' ≫ v)
    (r : w' ⟶ w2) (he : e ≫ u' = v ≫ r)
    (hτ : S.map kY ≫ τ.app (x, y) ≫ TD.map ((c.app x ≫ a) ×ₘ (c.app y ≫ b)) = sw ≫ r ≫ kX) :
    c.app (x ⊗ y) ≫ Functor.OplaxMonoidal.δ L x y ≫ νD.app (L.obj x, L.obj y) =
      S.map (νC.app (x, y)) ≫ τ.app (x, y) ≫ TD.map (c.app x ×ₘ c.app y) := by
  have : IsIso (TD.map (a ×ₘ b)) := by
    have : IsIso (a ×ₘ b) := (isIso_prod_iff D D (f := (a ×ₘ b))).2 ⟨(inferInstance : IsIso a), (inferInstance : IsIso b)⟩
    infer_instance
  refine (cancel_mono (TD.map (a ×ₘ b))).mp ?_
  have hn : νD.app (L.obj x, L.obj y) ≫ TD.map (a ×ₘ b) = (a ⊗ₘ b) ≫ νD.app (x', y') :=
    (νD.naturality (X := (L.obj x, L.obj y)) (Y := (x', y')) (a ×ₘ b)).symm
  have hp : TD.map (c.app x ×ₘ c.app y) ≫ TD.map (a ×ₘ b) =
      TD.map ((c.app x ≫ a) ×ₘ (c.app y ≫ b)) := by
    rw [← TD.map_comp]; rfl
  simp only [Category.assoc, hn, hp, hD, hC, Functor.map_comp, hτ]
  rw [reassoc_of% hδ, ← c.naturality_assoc, reassoc_of% he, reassoc_of% hs]
section
variable {A B D : Type*} [Category A] [Category B] [Category D] [Preadditive A] [Preadditive B] [Preadditive D]
  (F F' : A ⥤ B ⥤ D) [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  [F'.PreservesZeroMorphisms] [∀ X, (F'.obj X).PreservesZeroMorphisms] (e : F ≅ F')
  (K : CochainComplex A ℤ) (M : CochainComplex B ℤ)
  [HomologicalComplex.HasMapBifunctor K M F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor K M F' (ComplexShape.up ℤ)]
private theorem ι_isoOfNatIso_hom (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    HomologicalComplex.ιMapBifunctor K M F (ComplexShape.up ℤ) p q n h ≫
      (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F F' e K M).hom.f n =
    (e.hom.app (K.X p)).app (M.X q) ≫
      HomologicalComplex.ιMapBifunctor K M F' (ComplexShape.up ℤ) p q n h :=
  HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _
private theorem ι_isoOfNatIso_inv (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    HomologicalComplex.ιMapBifunctor K M F' (ComplexShape.up ℤ) p q n h ≫
      (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F F' e K M).inv.f n =
    (e.inv.app (K.X p)).app (M.X q) ≫
      HomologicalComplex.ιMapBifunctor K M F (ComplexShape.up ℤ) p q n h :=
  HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _
end

section
variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
  (F F' : A ⥤ A ⥤ A) (G G' : B ⥤ B ⥤ B)
  [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  [F'.PreservesZeroMorphisms] [∀ X, (F'.obj X).PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]
  [G'.PreservesZeroMorphisms] [∀ X, (G'.obj X).PreservesZeroMorphisms]
  (e : F ≅ F') (e' : G ≅ G') (Φ : A ⥤ B) [Φ.Additive]
  (K M : CochainComplex A ℤ)
  [HomologicalComplex.HasMapBifunctor K M F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor K M F' (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) G (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) G' (ComplexShape.up ℤ)]

private theorem mapBifunctorIso_square
    (d : (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor K M F (ComplexShape.up ℤ)) ⟶
      HomologicalComplex.mapBifunctor ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) G (ComplexShape.up ℤ))
    (δ : ∀ a b, Φ.obj ((F.obj a).obj b) ⟶ (G.obj (Φ.obj a)).obj (Φ.obj b))
    (hd : ∀ (p q n : ℤ) (h : p + q = n),
      Φ.map (HomologicalComplex.ιMapBifunctor K M F (ComplexShape.up ℤ) p q n h) ≫ d.f n =
        δ (K.X p) (M.X q) ≫
          HomologicalComplex.ιMapBifunctor ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) G (ComplexShape.up ℤ) p q n h)
    (T : (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor K M F' (ComplexShape.up ℤ)) ≅
      HomologicalComplex.mapBifunctor ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) G' (ComplexShape.up ℤ))
    (ε : ∀ a b, Φ.obj ((F'.obj a).obj b) ≅ (G'.obj (Φ.obj a)).obj (Φ.obj b))
    (hT : ∀ (p q n : ℤ) (h : p + q = n),
      HomologicalComplex.ιMapBifunctor ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) G' (ComplexShape.up ℤ) p q n h ≫
          T.inv.f n =
        (ε (K.X p) (M.X q)).inv ≫
          Φ.map (HomologicalComplex.ιMapBifunctor K M F' (ComplexShape.up ℤ) p q n h))
    (hε : ∀ a b, Φ.map ((e.hom.app a).app b) ≫ (ε a b).hom =
      δ a b ≫ (e'.hom.app (Φ.obj a)).app (Φ.obj b)) :
    d ≫ (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso G G' e' _ _).hom ≫ T.inv =
      (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F F' e K M).hom := by
  have key : T.inv ≫ (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F F' e K M).inv ≫ d ≫
      (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso G G' e' _ _).hom = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    have h1 := ι_isoOfNatIso_inv F F' e K M p q n h
    have h1' := congrArg (fun k => Φ.map k) h1
    simp only [Functor.map_comp] at h1'
    have h2 := ι_isoOfNatIso_hom G G' e' ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) p q n h
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id]
    rw [reassoc_of% (hT p q n h)]
    erw [reassoc_of% h1', reassoc_of% (hd p q n h), h2]
    have h3 : Φ.map ((e.inv.app (K.X p)).app (M.X q)) ≫ δ (K.X p) (M.X q) ≫
        (e'.hom.app (Φ.obj (K.X p))).app (Φ.obj (M.X q)) = (ε (K.X p) (M.X q)).hom := by
      rw [← hε, ← Φ.map_comp_assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, e.inv_hom_id]
      simp
    erw [reassoc_of% h3, Iso.inv_hom_id_assoc]
  have := congrArg (fun k => (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F F' e K M).hom ≫ T.hom ≫ k ≫ T.inv) key
  simpa [← Functor.map_comp_assoc] using this
end

private theorem comp_inv_square {D E : Type*} [Category D] [Category E] (S : D ⥤ E) {a b : D} {v w w' p : E}
    (e : a ≅ b) {t : v ⟶ w} {c : w ≅ w'} {g' : w' ⟶ p} {g : p ⟶ w'} {l : S.obj a ⟶ p}
    {r : v ⟶ p} [IsIso r] {τ : S.obj a ⟶ v} {n : S.obj b ⟶ p}
    (hm : τ = l ≫ inv r) (hr : r = t ≫ c.hom ≫ g') (hg : g' ≫ g = 𝟙 _)
    (h0 : l = S.map e.hom ≫ n) : S.map e.inv ≫ τ ≫ t = n ≫ g ≫ c.inv := by
  have ht : t = r ≫ g ≫ c.inv := by rw [hr]; simp [reassoc_of% hg]
  have hl : S.map e.inv ≫ l = n := by rw [h0]; simp [← Functor.map_comp_assoc]
  calc S.map e.inv ≫ τ ≫ t = S.map e.inv ≫ (l ≫ inv r) ≫ r ≫ g ≫ c.inv := by rw [hm, ← ht]
    _ = (S.map e.inv ≫ l) ≫ g ≫ c.inv := by simp
    _ = _ := by rw [hl]

end
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Prod
attribute [local instance] preservesSheafificationForgetAddCommGrpCatInst
attribute [local instance] wEqualsLocallyBijectiveAddCommGrpCatInst
set_option backward.isDefEq.respectTransparency false in
private theorem sheafTensorIso_hom_eq (X : Scheme.{u}) (A B : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :
   (Stacks.SheafOfModules.sheafTensorIso X.sheaf A B).hom = (A.tensorUnderlyingIso B).hom := by
  have h : ∀ M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf),
      TauCeti.SheafOfModules.sheafificationIso _ M = Stacks.SheafOfModules.counitIso X.sheaf M :=
    fun M => Iso.ext ((TauCeti.SheafOfModules.sheafificationIso_hom
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) M).trans rfl)
  refine Eq.trans ?_ (SheafOfModules.tensorUnderlyingIso_hom A B).symm
  rw [h A, h B]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem forget_μ_sheafTensorNatIso (X : Scheme.{u}) (A B : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :
    Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) A B ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).map
        (((Stacks.SheafOfModules.sheafTensorNatIso X.sheaf).hom.app A).app B) =
    (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
      (Stacks.PresheafOfModules.tensorObj (O := X.sheaf.obj) A.val B.val) := by
  have h1 := TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom X.sheaf A B
  have h0 : ((Stacks.SheafOfModules.sheafTensorNatIso X.sheaf).hom.app A).app B =
      (A.tensorUnderlyingIso B).hom ≫ (Stacks.SheafOfModules.Tensor.sheafificationIso X.sheaf).hom.app
        (Stacks.PresheafOfModules.tensorObj (O := X.sheaf.obj) A.val B.val) :=
    congrArg (fun k => k ≫ (Stacks.SheafOfModules.Tensor.sheafificationIso X.sheaf).hom.app
        (Stacks.PresheafOfModules.tensorObj (O := X.sheaf.obj) A.val B.val)) (sheafTensorIso_hom_eq X A B)
  rw [h0, Functor.map_comp, ← Category.assoc, h1]
  exact (congrArg (fun k => k ≫ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).map
      ((Stacks.SheafOfModules.Tensor.sheafificationIso X.sheaf).hom.app
        (Stacks.PresheafOfModules.tensorObj (O := X.sheaf.obj) A.val B.val)))
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app X.sheaf (A.val ⊗ B.val))).trans
    (Stacks.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app X.sheaf
      (Stacks.PresheafOfModules.tensorObj (O := X.sheaf.obj) A.val B.val))

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_sheafTensorNatIso_comparison {X Y : Scheme.{u}} (f : X ⟶ Y) (A B : Y.Modules) :
    (Scheme.Modules.pullback f).map (((Stacks.SheafOfModules.sheafTensorNatIso Y.sheaf).hom.app A).app B) ≫
        (Stacks.Cohomology.DerivedPullbackTensor.comparisonAppIso f.toLRSHom.toShHom A B).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A B ≫
        ((Stacks.SheafOfModules.sheafTensorNatIso X.sheaf).hom.app
          ((Scheme.Modules.pullback f).obj A)).app ((Scheme.Modules.pullback f).obj B) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := Y.sheaf) (M := A) (N := B) ?_
  refine Stacks.PresheafOfModules.tensorObj_hom_ext (O := Y.sheaf.obj) (F := A.val) (G := B.val) (fun U x y => ?_)
  have hY := forget_μ_sheafTensorNatIso Y A B
  have hX := forget_μ_sheafTensorNatIso X ((Scheme.Modules.pullback f).obj A) ((Scheme.Modules.pullback f).obj B)
  have hc := Stacks.RingedSpace.comparisonTranspose_unit_tmul f.toLRSHom.toShHom A B U x y
  have hδ := SheafOfModules.pullback_δ_app_unit_tmul f.toRingCatSheafHom A B U x y
  have hL : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullback f).map (((Stacks.SheafOfModules.sheafTensorNatIso Y.sheaf).hom.app A).app B) ≫
        (Stacks.Cohomology.DerivedPullbackTensor.comparisonAppIso f.toLRSHom.toShHom A B).hom) =
      ((Stacks.SheafOfModules.sheafTensorNatIso Y.sheaf).hom.app A).app B ≫
        Stacks.RingedSpace.comparisonTranspose f.toLRSHom.toShHom A B :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _).trans
      (congrArg _ (Stacks.RingedSpace.homEquiv_comparison f.toLRSHom.toShHom A B))
  have eL := (Stacks.PresheafOfModules.hom_congr_apply' (congrArg (fun k => k ≫ (SheafOfModules.forget _).map
      (Stacks.RingedSpace.comparisonTranspose f.toLRSHom.toShHom A B)) hY) U (x ⊗ₜ y)).trans hc
  have eX := Stacks.PresheafOfModules.hom_congr_apply' hX ((TopologicalSpace.Opens.map f.base).op.obj U)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).val.app U x ⊗ₜ
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B).val.app U y)
  have eR := (congrArg (fun z => (((Stacks.SheafOfModules.sheafTensorNatIso X.sheaf).hom.app
          ((Scheme.Modules.pullback f).obj A)).app ((Scheme.Modules.pullback f).obj B)).val.app
            ((TopologicalSpace.Opens.map f.base).op.obj U) z) hδ).trans eX
  rw [hL]
  exact eL.trans eR.symm


/-- The Stacks sheaf tensor, written over `X.Modules`. -/
private noncomputable abbrev stacksTensor (X : Scheme.{0}) : X.Modules ⥤ X.Modules ⥤ X.Modules :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.sheaf
private theorem stacksTensor_preservesZero (X : Scheme.{0}) : (stacksTensor X).PreservesZeroMorphisms :=
  haveI : (stacksTensor X).Additive := Stacks.SheafOfModules.Tensor.sheafTensor_additive X.sheaf
  Functor.preservesZeroMorphisms_of_additive _
private theorem stacksTensor_obj_preservesZero (X : Scheme.{0}) (M : X.Modules) :
    ((stacksTensor X).obj M).PreservesZeroMorphisms :=
  haveI : ((stacksTensor X).obj M).Additive := Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive X.sheaf M
  Functor.preservesZeroMorphisms_of_additive _
attribute [local instance] stacksTensor_preservesZero stacksTensor_obj_preservesZero
/-- The comparison of the two tensors, written over `X.Modules`. -/
private noncomputable abbrev stacksTensorIso (X : Scheme.{0}) : curriedTensor X.Modules ≅ stacksTensor X :=
  Stacks.SheafOfModules.sheafTensorNatIso X.sheaf

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_mapBifunctorIso_comparison {X Y : Scheme.{0}} (f : X ⟶ Y) (K M : CochainComplex Y.Modules ℤ)
    (d : ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.mapBifunctor K M (curriedTensor Y.Modules) (ComplexShape.up ℤ)) ⟶
      HomologicalComplex.mapBifunctor
        (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
        (curriedTensor X.Modules) (ComplexShape.up ℤ))
    (hd : ∀ (p q n : ℤ) (h : p + q = n),
      (Scheme.Modules.pullback f).map
          (HomologicalComplex.ιMapBifunctor K M (curriedTensor Y.Modules) (ComplexShape.up ℤ) p q n h) ≫
          d.f n =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (K.X p) (M.X q) ≫
          HomologicalComplex.ιMapBifunctor
            (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
            (curriedTensor X.Modules) (ComplexShape.up ℤ) p q n h) :
    d ≫ (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso (curriedTensor X.Modules)
          (stacksTensor X)
          (stacksTensorIso X) _ _).hom ≫
        (Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso
          f.toLRSHom.toShHom K M).inv =
      ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso (curriedTensor Y.Modules)
          (stacksTensor Y)
          (stacksTensorIso Y) K M).hom :=
  mapBifunctorIso_square (curriedTensor Y.Modules)
    (stacksTensor Y)
    (curriedTensor X.Modules)
    (stacksTensor X)
    (stacksTensorIso Y)
    (stacksTensorIso X)
    (Scheme.Modules.pullback f) K M d
    (fun a b => Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) a b) hd
    (Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso
      f.toLRSHom.toShHom K M)
    (fun a b => Stacks.Cohomology.DerivedPullbackTensor.comparisonAppIso f.toLRSHom.toShHom a b)
    (fun p q n h => Stacks.Cohomology.DerivedPullbackTensor.ι_pullbackTensorComplexIsoOfIsIso_inv
      f.toLRSHom.toShHom K M p q n h)
    (fun a b => pullback_sheafTensorNatIso_comparison f a b)

attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

open scoped CategoryTheory.Prod
attribute [local instance] Stacks.SheafOfModules.wEqualsLocallyBijective_opens


set_option quotPrecheck false in
local notation "ct[" f "]" =>
  (@Functor.totalLeftDerivedCounit _ _ _ _ _ _
    ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp
    (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose)
set_option quotPrecheck false in
local notation "Pc[" f "]" =>
  ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))
/-- K-flat with flat terms. -/
private abbrev IsFlatKFlat (X : Scheme.{0}) (K : CochainComplex X.Modules ℤ) : Prop :=
  letI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  K.IsKFlat ∧ ∀ i, _root_.Flat.{0} X.sheaf (K.X i)
attribute [local instance] HodgeAtoms.schemeDerivedMonoidal

private theorem natTrans_ext_of_objects {C D : Type*} [Category C] [Category D] {F G : C × C ⥤ D}
    {α β : F ⟶ G} (p : C → Prop) (hp : ∀ A, ∃ x, p x ∧ Nonempty (x ≅ A))
    (h : ∀ x y, p x → p y → α.app (x, y) = β.app (x, y)) : α = β := by
  ext ⟨A, B⟩
  obtain ⟨x, hx, ⟨i⟩⟩ := hp A
  obtain ⟨y, hy, ⟨j⟩⟩ := hp B
  have e : (x, y) ≅ (A, B) := Iso.prod i j
  rw [← cancel_epi (F.map e.hom), α.naturality, β.naturality, h x y hx hy]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_flatKFlat_model (Y : Scheme.{0}) (A : DerivedCategory Y.Modules) :
    ∃ x, (∃ K, IsFlatKFlat Y K ∧ x = DerivedCategory.Q.obj K) ∧ Nonempty (x ≅ A) := by
  let data := SchemeFlatCochain.localizationData.{0, 1} Y.sheaf
  haveI : data.functor.IsLocalization data.weakEquivalences := data.isLocalization
  haveI : data.functor.EssSurj := Localization.essSurj data.functor data.weakEquivalences
  let K := data.functor.objPreimage A
  exact ⟨_, ⟨K.obj, K.property, rfl⟩,
    ⟨((DerivedCategory.quotientCompQhIso Y.Modules).app K.obj).symm ≪≫
      data.functor.objObjPreimageIso A⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The tensorator of the localization on flat K-flat complexes. This is the construction of
`schemeDerivedFlatTensorIso`, written out here because the body of `ringedSiteDerivedFlatTensorIso`
is sealed and `derivedTensorComparison_app_flat` needs the value of this map. -/
private noncomputable def flatTensorIso (X : Scheme.{0}) (K M : CochainComplex X.Modules ℤ)
    (hK : IsFlatKFlat X K) (hM : IsFlatKFlat X M) :
    DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj M ≅
      DerivedCategory.Q.obj (HomologicalComplex.mapBifunctor K M (curriedTensor X.Modules)
        (ComplexShape.up ℤ)) :=
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    schemeDerivedMonoidal X
  letI : MonoidalPreadditive (SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : MonoidalCategory (CochainComplex
      (SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  let S := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
  letI : S.IsMonoidal := _root_.flat_kflat_monoidal_closure X.sheaf
  letI : (S.ι ⋙ DerivedCategory.Q).Monoidal := SchemeFlatCochain.quotientMonoidal.{0, 1} X.sheaf
  Functor.Monoidal.μIso (S.ι ⋙ DerivedCategory.Q) ⟨K, hK⟩ ⟨M, hM⟩

set_option backward.isDefEq.respectTransparency false in
private theorem derivedTensorComparison_app_flat (X : Scheme.{0}) (K M : CochainComplex X.Modules ℤ) (hK : IsFlatKFlat X K) (hM : IsFlatKFlat X M) :
    (schemeDerivedTensorComparison X).hom.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj M) =
      (flatTensorIso X K M hK hM).hom ≫
        DerivedCategory.Q.map
          (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso
            (curriedTensor X.Modules) (stacksTensor X) (stacksTensorIso X) K M).hom ≫
        ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf).comparison K M
          (HodgeAtoms.stacksIsKFlat_of_isKFlat X.sheaf K hK.1)
          (HodgeAtoms.stacksIsKFlat_of_isKFlat X.sheaf M hM.1)).inv :=
  schemeDerivedTensorComparison_whisker_app_of_flat X K M hK hM

open Stacks.Cohomology.DerivedPullbackTensor in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackTensorComparison_app_kFlat {X Y : Scheme.{0}} (f : X ⟶ Y) (K M : CochainComplex Y.Modules ℤ)
    (hK : Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y.toRingedSpace K)
    (hM : Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y.toRingedSpace M)
    (hPK : Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat X.toRingedSpace
      ((pullbackComplex f.toLRSHom.toShHom).obj K))
    (hPM : Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat X.toRingedSpace
      ((pullbackComplex f.toLRSHom.toShHom).obj M)) :
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom).map
        ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Y.sheaf).comparison
          K M hK hM).inv ≫
      (Stacks.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f.toLRSHom.toShHom).app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj M) ≫
      (Functor.uncurry.obj
        (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
        ((derivedPullbackNatTrans f.toLRSHom.toShHom).app K ×ₘ
          (derivedPullbackNatTrans f.toLRSHom.toShHom).app M) =
    (derivedPullbackNatTrans f.toLRSHom.toShHom).app
        ((totalComplexPair (Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf)).obj
          (K, M)) ≫
      DerivedCategory.Q.map ((pullbackTensorComplexNatIso f.toLRSHom.toShHom).hom.app (K, M)) ≫
      ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf).comparison
        ((pullbackComplex f.toLRSHom.toShHom).obj K) ((pullbackComplex f.toLRSHom.toShHom).obj M)
        hPK hPM).inv := by
  let φ := f.toLRSHom.toShHom
  haveI : IsIso ((rightComparison φ).app (K, M)) := isIso_rightComparison_app φ K M hK hM
  have hmodel : (Stacks.Cohomology.DerivedProjectionFormula.pullbackTensorComparison φ).app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj M) =
      (leftComparison φ).app (K, M) ≫ inv ((rightComparison φ).app (K, M)) :=
    (derivedPullbackTensorIso_hom_app_of_kFlat φ K M hK hM).trans rfl
  have htoT := (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    X.sheaf).toTensor_eq_comparison ((pullbackComplex φ).obj K) ((pullbackComplex φ).obj M) hPK hPM
  have hright : (rightComparison φ).app (K, M) =
      (Functor.uncurry.obj
        (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
        ((derivedPullbackNatTrans φ).app K ×ₘ (derivedPullbackNatTrans φ).app M) ≫
      ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf).comparison
        ((pullbackComplex φ).obj K) ((pullbackComplex φ).obj M) hPK hPM).hom ≫
      DerivedCategory.Q.map ((pullbackTensorComplexNatIso φ).inv.app (K, M)) := by
    rw [← htoT]; rfl
  have h0 : (leftComparison φ).app (K, M) =
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback φ).map
        ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Y.sheaf).comparison
          K M hK hM).hom ≫ (derivedPullbackNatTrans φ).app
      ((totalComplexPair (Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf)).obj
        (K, M)) := by
    rw [← (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
      Y.sheaf).toTensor_eq_comparison K M hK hM]; rfl
  have hg : DerivedCategory.Q.map ((pullbackTensorComplexNatIso φ).inv.app (K, M)) ≫
      DerivedCategory.Q.map ((pullbackTensorComplexNatIso φ).hom.app (K, M)) = 𝟙 _ :=
    (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg (fun k => DerivedCategory.Q.map k)
        ((pullbackTensorComplexNatIso φ).inv_hom_id_app (K, M))).trans (DerivedCategory.Q.map_id _))
  exact comp_inv_square _ _ hmodel hright hg h0

set_option backward.isDefEq.respectTransparency false in
private theorem tensorCompat_δdesc {X Y : Scheme.{0}} (f : X ⟶ Y) :
  let AY := SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
  let AX := SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
  letI : MonoidalPreadditive AY := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  letI : MonoidalPreadditive AX := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData Y.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  let CY := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
  letI : CY.IsMonoidal := _root_.flat_kflat_monoidal_closure Y.sheaf
  letI : CX.IsMonoidal := _root_.flat_kflat_monoidal_closure X.sheaf
  let qY : CY.FullSubcategory ⥤ DerivedCategory AY := CY.ι ⋙ DerivedCategory.Q
  let qX : CX.FullSubcategory ⥤ DerivedCategory AX := CX.ι ⋙ DerivedCategory.Q
  letI : qY.Monoidal := SchemeFlatCochain.quotientMonoidal.{0, 1} Y.sheaf
  letI : qX.Monoidal := SchemeFlatCochain.quotientMonoidal.{0, 1} X.sheaf
  let QY : CY.FullSubcategory ⥤ DerivedCategory AY :=
    (SchemeFlatCochain.localizationData Y.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory AX :=
    (SchemeFlatCochain.localizationData X.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
  let eY : QY ≅ qY := Functor.isoWhiskerLeft CY.ι (DerivedCategory.quotientCompQhIso AY)
  let eX : QX ≅ qX := Functor.isoWhiskerLeft CX.ι (DerivedCategory.quotientCompQhIso AX)
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q (C := AX)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)) :=
    (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let L : DerivedCategory AY ⥤ DerivedCategory AX :=
    (P ⋙ DerivedCategory.Q (C := AX)).totalLeftDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
  let counit := (P ⋙ DerivedCategory.Q (C := AX)).totalLeftDerivedCounit
    DerivedCategory.Q (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
  letI : L.OplaxMonoidal := schemeDerivedPullbackOplax f
  let φ : X.toRingedSpace ⟶ Y.toRingedSpace := f.toLRSHom.toShHom
  let S : DerivedCategory AY ⥤ DerivedCategory AX :=
    @Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
      (HasDerivedCategory.standard _) inferInstance
    ∀ (hpres : ∀ K : CY.FullSubcategory, CX (P.obj K.obj))
      (g : (CX.lift (CY.ι ⋙ P) hpres).OplaxMonoidal),
    let G : CY.FullSubcategory ⥤ CX.FullSubcategory := CX.lift (CY.ι ⋙ P) hpres
    letI : G.OplaxMonoidal := g
    let c : ∀ J : CY.FullSubcategory, L.obj (QY.obj J) ⟶ QX.obj (G.obj J) :=
      fun J => L.map ((DerivedCategory.quotientCompQhIso AY).hom.app J.obj) ≫
        counit.app J.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj J.obj)
    ∀ (hdescδ : ∀ (K M : CY.FullSubcategory),
        Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
          c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M)
      (K M : CY.FullSubcategory),
      Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj) (DerivedCategory.Q.obj M.obj) ≫
          (counit.app K.obj ⊗ₘ counit.app M.obj) =
        L.map (Functor.Monoidal.μIso qY K M).hom ≫
          counit.app (K ⊗ M).obj ≫
            (eX.inv.app (G.obj (K ⊗ M)) ≫
              Functor.OplaxMonoidal.δ (G ⋙ QX) K M ≫
                (eX.hom.app (G.obj K) ⊗ₘ eX.hom.app (G.obj M))) := by
  intro AY AX CY CX qY qX QY QX eY eX P L counit φ S hpres g G c hdescδ K M
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
  letI : MonoidalCategory (DerivedCategory Y.Modules) := schemeDerivedMonoidal Y
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalPreadditive AY := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  letI : MonoidalPreadditive AX := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData Y.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  letI : CY.IsMonoidal := _root_.flat_kflat_monoidal_closure Y.sheaf
  letI : CX.IsMonoidal := _root_.flat_kflat_monoidal_closure X.sheaf
  letI : qY.Monoidal := SchemeFlatCochain.quotientMonoidal.{0, 1} Y.sheaf
  letI : qX.Monoidal := SchemeFlatCochain.quotientMonoidal.{0, 1} X.sheaf
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
  letI : (P ⋙ DerivedCategory.Q (C := AX)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)) :=
    (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  letI : L.OplaxMonoidal := schemeDerivedPullbackOplax f
  letI : G.OplaxMonoidal := g
  letI : ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf : AY ⥤ AY ⥤ AY)).Additive :=
    Stacks.SheafOfModules.Tensor.sheafTensor_additive Y.sheaf
  letI : ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.sheaf : AX ⥤ AX ⥤ AX)).Additive :=
    Stacks.SheafOfModules.Tensor.sheafTensor_additive X.sheaf
  letI : ∀ M : AY, (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf : AY ⥤ AY ⥤ AY)).obj M).Additive :=
    fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive Y.sheaf M
  letI : ∀ M : AX, (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.sheaf : AX ⥤ AX ⥤ AX)).obj M).Additive :=
    fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive X.sheaf M
  letI : ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf : AY ⥤ AY ⥤ AY)).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
  letI : ((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.sheaf : AX ⥤ AX ⥤ AX)).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
  letI : ∀ M : AY, (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Y.sheaf : AY ⥤ AY ⥤ AY)).obj M).PreservesZeroMorphisms :=
    fun M => CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
  letI : ∀ M : AX, (((Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.sheaf : AX ⥤ AX ⥤ AX)).obj M).PreservesZeroMorphisms :=
    fun M => CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
  have h2 : Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫
      ((L.map (eY.hom.app K) ≫ counit.app K.obj ≫ eX.inv.app (G.obj K)) ⊗ₘ
        (L.map (eY.hom.app M) ≫ counit.app M.obj ≫ eX.inv.app (G.obj M)))
    = (L.map (eY.hom.app (K ⊗ M)) ≫ counit.app (K ⊗ M).obj ≫
        eX.inv.app (G.obj (K ⊗ M))) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M :=
    hdescδ K M
  have hδcomp : Functor.OplaxMonoidal.δ (QY ⋙ L) K M
      = L.map (Functor.OplaxMonoidal.δ QY K M) ≫
        Functor.OplaxMonoidal.δ L (QY.obj K) (QY.obj M) :=
    Functor.OplaxMonoidal.comp_δ QY L K M
  have hδqY : Functor.OplaxMonoidal.δ qY K M
      = eY.inv.app (K ⊗ M) ≫ Functor.OplaxMonoidal.δ QY K M ≫
        (eY.hom.app K ⊗ₘ eY.hom.app M) :=
    Functor.Monoidal.transport_δ eY K M
  have step1a : eY.hom.app (K ⊗ M) ≫ Functor.OplaxMonoidal.δ qY K M
      = Functor.OplaxMonoidal.δ QY K M ≫ (eY.hom.app K ⊗ₘ eY.hom.app M) := by
    rw [hδqY]
    simp [Category.assoc]
  have step2 : L.map (eY.hom.app K ⊗ₘ eY.hom.app M) ≫
        Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
          (DerivedCategory.Q.obj M.obj)
      = Functor.OplaxMonoidal.δ L (QY.obj K) (QY.obj M) ≫
        (L.map (eY.hom.app K) ⊗ₘ L.map (eY.hom.app M)) :=
    (Functor.OplaxMonoidal.δ_natural L (eY.hom.app K) (eY.hom.app M)).symm
  rw [hδcomp] at h2
  have hL : L.map (eY.hom.app (K ⊗ M)) ≫ (L.map (Functor.Monoidal.μIso qY K M).inv ≫
        Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
          (DerivedCategory.Q.obj M.obj) ≫
        (counit.app K.obj ⊗ₘ counit.app M.obj) ≫
        (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M)))
      = Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫
        ((L.map (eY.hom.app K) ≫ counit.app K.obj ≫ eX.inv.app (G.obj K)) ⊗ₘ
          (L.map (eY.hom.app M) ≫ counit.app M.obj ≫ eX.inv.app (G.obj M))) := by
    rw [hδcomp, ← Category.assoc, ← Functor.map_comp, Functor.Monoidal.μIso_inv, step1a,
      Functor.map_comp]
    simp only [Category.assoc, reassoc_of% step2,
      MonoidalCategory.tensorHom_comp_tensorHom]
  have hcanc : L.map (Functor.Monoidal.μIso qY K M).inv ≫
        Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
          (DerivedCategory.Q.obj M.obj) ≫
        (counit.app K.obj ⊗ₘ counit.app M.obj) ≫
        (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M))
      = counit.app (K ⊗ M).obj ≫ eX.inv.app (G.obj (K ⊗ M)) ≫
        Functor.OplaxMonoidal.δ (G ⋙ QX) K M := by
    refine (cancel_epi (L.map (eY.hom.app (K ⊗ M)))).mp ?_
    rw [hL, hδcomp]
    simp only [Category.assoc] at h2 ⊢
    exact h2
  have key : Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
        (DerivedCategory.Q.obj M.obj) ≫
        (counit.app K.obj ⊗ₘ counit.app M.obj) ≫
        (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M))
      = L.map (Functor.Monoidal.μIso qY K M).hom ≫
        counit.app (K ⊗ M).obj ≫ eX.inv.app (G.obj (K ⊗ M)) ≫
        Functor.OplaxMonoidal.δ (G ⋙ QX) K M := by
    have hpre := congrArg (fun t => L.map (Functor.Monoidal.μIso qY K M).hom ≫ t) hcanc
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, L.map_id,
      Category.id_comp] at hpre
    exact hpre
  calc Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
          (DerivedCategory.Q.obj M.obj) ≫
          (counit.app K.obj ⊗ₘ counit.app M.obj)
      = (Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
            (DerivedCategory.Q.obj M.obj) ≫
          (counit.app K.obj ⊗ₘ counit.app M.obj) ≫
          (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M))) ≫
        (eX.hom.app (G.obj K) ⊗ₘ eX.hom.app (G.obj M)) := by
        show Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
              (DerivedCategory.Q.obj M.obj) ≫
            (counit.app K.obj ⊗ₘ counit.app M.obj)
          = (Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj)
                (DerivedCategory.Q.obj M.obj) ≫
              (counit.app K.obj ⊗ₘ counit.app M.obj) ≫
              ((DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj) ⊗ₘ
                (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj))) ≫
            ((DerivedCategory.quotientCompQhIso AX).hom.app (P.obj K.obj) ⊗ₘ
              (DerivedCategory.quotientCompQhIso AX).hom.app (P.obj M.obj))
        simp [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    _ = L.map (Functor.Monoidal.μIso qY K M).hom ≫
          counit.app (K ⊗ M).obj ≫
          (eX.inv.app (G.obj (K ⊗ M)) ≫
            Functor.OplaxMonoidal.δ (G ⋙ QX) K M ≫
            (eX.hom.app (G.obj K) ⊗ₘ eX.hom.app (G.obj M))) := by
        rw [key]
        simp only [Category.assoc]


set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem pullback_δ_flat {X Y : Scheme.{0}} (f : X ⟶ Y) (K M : CochainComplex Y.Modules ℤ)
    (hK : IsFlatKFlat Y K) (hM : IsFlatKFlat Y M) :
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    ∃ (hPK : IsFlatKFlat X (Pc[f].obj K)) (hPM : IsFlatKFlat X (Pc[f].obj M))
      (d : Pc[f].obj (HomologicalComplex.mapBifunctor K M (curriedTensor Y.Modules)
          (ComplexShape.up ℤ)) ⟶
        HomologicalComplex.mapBifunctor (Pc[f].obj K) (Pc[f].obj M) (curriedTensor X.Modules)
          (ComplexShape.up ℤ)),
      (∀ (p q n : ℤ) (h : p + q = n),
        (Scheme.Modules.pullback f).map
          (HomologicalComplex.ιMapBifunctor K M (curriedTensor Y.Modules) (ComplexShape.up ℤ) p q n h) ≫
          d.f n =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (K.X p) (M.X q) ≫
          HomologicalComplex.ιMapBifunctor (Pc[f].obj K) (Pc[f].obj M)
            (curriedTensor X.Modules) (ComplexShape.up ℤ) p q n h) ∧
      IsIso (ct[f].app K) ∧ IsIso (ct[f].app M) ∧
      Functor.OplaxMonoidal.δ L[f] (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) ≫
          (ct[f].app K ⊗ₘ ct[f].app M) ≫ (flatTensorIso X _ _ hPK hPM).hom =
        L[f].map (flatTensorIso Y K M hK hM).hom ≫
          ct[f].app (HomologicalComplex.mapBifunctor K M (curriedTensor Y.Modules)
            (ComplexShape.up ℤ)) ≫ DerivedCategory.Q.map d := by
  classical
  let AY := SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
  let AX := SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
  letI : MonoidalPreadditive AY := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  letI : MonoidalPreadditive AX := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData Y.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  let CY := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
  letI : CY.IsMonoidal := _root_.flat_kflat_monoidal_closure Y.sheaf
  letI : CX.IsMonoidal := _root_.flat_kflat_monoidal_closure X.sheaf
  let qY : CY.FullSubcategory ⥤ DerivedCategory AY := CY.ι ⋙ DerivedCategory.Q
  let qX : CX.FullSubcategory ⥤ DerivedCategory AX := CX.ι ⋙ DerivedCategory.Q
  letI : qY.Monoidal := SchemeFlatCochain.quotientMonoidal.{0, 1} Y.sheaf
  letI : qX.Monoidal := SchemeFlatCochain.quotientMonoidal.{0, 1} X.sheaf
  let QY : CY.FullSubcategory ⥤ DerivedCategory AY :=
    (SchemeFlatCochain.localizationData Y.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory AX :=
    (SchemeFlatCochain.localizationData X.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
  let eY : QY ≅ qY := Functor.isoWhiskerLeft CY.ι (DerivedCategory.quotientCompQhIso AY)
  let eX : QX ≅ qX := Functor.isoWhiskerLeft CX.ι (DerivedCategory.quotientCompQhIso AX)
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q (C := AX)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)) :=
    (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let L : DerivedCategory AY ⥤ DerivedCategory AX :=
    (P ⋙ DerivedCategory.Q (C := AX)).totalLeftDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
  let counit := (P ⋙ DerivedCategory.Q (C := AX)).totalLeftDerivedCounit
    DerivedCategory.Q (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
  letI : L.OplaxMonoidal := schemeDerivedPullbackOplax f
  obtain ⟨hpres, g, hsummand, _hunit, hciso, hdescδ, _hdescη⟩ :=
    (schemeDerivedPullbackOplaxMonoidal f).choose_spec
  let G : CY.FullSubcategory ⥤ CX.FullSubcategory := CX.lift (CY.ι ⋙ P) hpres
  letI : G.OplaxMonoidal := g
  have hcounit_iso : ∀ K : CY.FullSubcategory, IsIso (counit.app K.obj) := by
    intro K
    haveI : IsIso (L.map (eY.hom.app K) ≫ counit.app K.obj ≫
        eX.inv.app (G.obj K)) := hciso K
    haveI : IsIso (counit.app K.obj ≫ eX.inv.app (G.obj K)) :=
      CategoryTheory.IsIso.of_isIso_comp_left (L.map (eY.hom.app K)) _
    exact CategoryTheory.IsIso.of_isIso_comp_right (counit.app K.obj) (eX.inv.app (G.obj K))
  have hδdesc : ∀ (K M : CY.FullSubcategory),
      Functor.OplaxMonoidal.δ L (DerivedCategory.Q.obj K.obj) (DerivedCategory.Q.obj M.obj) ≫
          (counit.app K.obj ⊗ₘ counit.app M.obj) =
        L.map (Functor.Monoidal.μIso qY K M).hom ≫
          counit.app (K ⊗ M).obj ≫
            (eX.inv.app (G.obj (K ⊗ M)) ≫
              Functor.OplaxMonoidal.δ (G ⋙ QX) K M ≫
                (eX.hom.app (G.obj K) ⊗ₘ eX.hom.app (G.obj M))) :=
    tensorCompat_δdesc f hpres g hdescδ
  have hT : ∀ (K M : CY.FullSubcategory),
      (eX.inv.app (G.obj (K ⊗ M)) ≫
        Functor.OplaxMonoidal.δ (G ⋙ QX) K M ≫
          (eX.hom.app (G.obj K) ⊗ₘ eX.hom.app (G.obj M))) ≫
          (Functor.Monoidal.μIso qX (G.obj K) (G.obj M)).hom
        = DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom := by
    intro K M
    have hδcomp : Functor.OplaxMonoidal.δ (G ⋙ QX) K M
        = QX.map (Functor.OplaxMonoidal.δ G K M) ≫
          Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M) :=
      Functor.OplaxMonoidal.comp_δ G QX K M
    have hδQX : Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M)
        = (Functor.Monoidal.μIso QX (G.obj K) (G.obj M)).inv :=
      (Functor.Monoidal.μIso_inv QX (G.obj K) (G.obj M)).symm
    have hμqX : (Functor.Monoidal.μIso qX (G.obj K) (G.obj M)).hom
        = (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M)) ≫
          (Functor.Monoidal.μIso QX (G.obj K) (G.obj M)).hom ≫
          eX.hom.app (G.obj K ⊗ G.obj M) := by
      rw [Functor.Monoidal.μIso_hom]
      exact Functor.Monoidal.transport_μ eX _ _
    have hnat := eX.hom.naturality (Functor.OplaxMonoidal.δ G K M)
    rw [hδcomp, hδQX, hμqX]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id,
      Iso.inv_hom_id, Category.id_comp, Category.comp_id, reassoc_of% hnat]
    simp [qX]
  refine ⟨hpres ⟨K, hK⟩, hpres ⟨M, hM⟩, (Functor.OplaxMonoidal.δ G ⟨K, hK⟩ ⟨M, hM⟩).hom,
    fun p q n h => hsummand ⟨K, hK⟩ ⟨M, hM⟩ p q n h, hcounit_iso ⟨K, hK⟩, hcounit_iso ⟨M, hM⟩, ?_⟩
  have h1 := congrArg (fun k => k ≫
    (Functor.Monoidal.μIso qX (G.obj ⟨K, hK⟩) (G.obj ⟨M, hM⟩)).hom) (hδdesc ⟨K, hK⟩ ⟨M, hM⟩)
  have h2 := hT ⟨K, hK⟩ ⟨M, hM⟩
  refine (Category.assoc _ _ _).symm.trans (h1.trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (fun k => L.map _ ≫ k) ?_)
  exact (Category.assoc _ _ _).trans (congrArg (fun k => counit.app _ ≫ k) h2)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem tensorCompat_app_flat {X Y : Scheme.{0}} (f : X ⟶ Y)
    (c0 : L[f] ≅
      @Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
        (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
        inferInstance)
    (hc0 : ∀ T : CochainComplex Y.Modules ℤ,
      c0.inv.app (DerivedCategory.Q.obj T) ≫
          (@Functor.totalLeftDerivedCounit _ _ _ _ _ _
            ((Scheme.Modules.pullback f).mapHomologicalComplex
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q (C := X.Modules))
            DerivedCategory.Q
            (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
            DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp
            (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback
              f).choose).app T =
        (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans
          f.toLRSHom.toShHom).app T)
    (K M : CochainComplex Y.Modules ℤ) (hK : IsFlatKFlat Y K) (hM : IsFlatKFlat Y M) :
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    c0.inv.app (DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj M) ≫
        Functor.OplaxMonoidal.δ L[f] (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) ≫
        (schemeDerivedTensorComparison X).hom.app
          (L[f].obj (DerivedCategory.Q.obj K), L[f].obj (DerivedCategory.Q.obj M)) =
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom).map
          ((schemeDerivedTensorComparison Y).hom.app
            (DerivedCategory.Q.obj K, DerivedCategory.Q.obj M)) ≫
        (Stacks.Cohomology.DerivedProjectionFormula.pullbackTensorComparison
          f.toLRSHom.toShHom).app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj M) ≫
        (Functor.uncurry.obj
          (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
          (c0.inv.app (DerivedCategory.Q.obj K) ×ₘ c0.inv.app (DerivedCategory.Q.obj M)) := by
  letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
  obtain ⟨hPK, hPM, d, hd, iK, iM, hδ⟩ := pullback_δ_flat f K M hK hM
  have he0 := pullback_mapBifunctorIso_comparison f K M d hd
  have he : DerivedCategory.Q.map d ≫ DerivedCategory.Q.map
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso
          (curriedTensor X.Modules) (stacksTensor X) (stacksTensorIso X) (Pc[f].obj K) (Pc[f].obj M)).hom =
      DerivedCategory.Q.map (Pc[f].map
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso
          (curriedTensor Y.Modules) (stacksTensor Y) (stacksTensorIso Y) K M).hom) ≫
      DerivedCategory.Q.map (Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso
          f.toLRSHom.toShHom K M).hom := by
    rw [← he0]
    simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs := ((Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans
      f.toLRSHom.toShHom).naturality
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso
          (curriedTensor Y.Modules) (stacksTensor Y) (stacksTensorIso Y) K M).hom).trans
    ((congrArg (fun k => k ≫ _) (hc0 _).symm).trans (Category.assoc _ _ _))
  have hτ := pullbackTensorComparison_app_kFlat f K M (HodgeAtoms.stacksIsKFlat_of_isKFlat Y.sheaf K hK.1)
    (HodgeAtoms.stacksIsKFlat_of_isKFlat Y.sheaf M hM.1)
    (HodgeAtoms.stacksIsKFlat_of_isKFlat X.sheaf (Pc[f].obj K) hPK.1)
    (HodgeAtoms.stacksIsKFlat_of_isKFlat X.sheaf (Pc[f].obj M) hPM.1)
  rw [← hc0 K, ← hc0 M] at hτ
  exact tensorCompat_square L[f]
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom)
    (TC := Functor.uncurry.obj
      (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
    (TD := Functor.uncurry.obj
      (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
    (schemeDerivedTensorComparison Y).hom (schemeDerivedTensorComparison X).hom
    (Stacks.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f.toLRSHom.toShHom) c0.inv
    (ct[f].app K) (ct[f].app M) _ _ _ (derivedTensorComparison_app_flat Y K M hK hM) _ _ _ (derivedTensorComparison_app_flat X _ _ hPK hPM)
    _ (DerivedCategory.Q.map d) hδ _ _ hs _ he hτ

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of the derived tensor comparisons for a morphism of
schemes: the comparison from the Stacks derived pullback to the native derived
pullback, when it satisfies the counit triangle, carries the project oplax
tensor comparison (composed with the derived tensor comparison on the source)
to the Stacks pullback tensor comparison (precomposed with the derived tensor
comparison on the target). -/
@[blueprint "tensor_compat_chart_family"]
theorem tensorCompat_chartFamily {X Y : Scheme.{0}} (f : X ⟶ Y)
    (c0 : L[f] ≅
      @Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
        (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
        inferInstance)
    (hc0 : ∀ T : CochainComplex Y.Modules ℤ,
      c0.inv.app (DerivedCategory.Q.obj T) ≫
          (@Functor.totalLeftDerivedCounit _ _ _ _ _ _
            ((Scheme.Modules.pullback f).mapHomologicalComplex
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q (C := X.Modules))
            DerivedCategory.Q
            (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
            DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp
            (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback
              f).choose).app T =
        (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans
          f.toLRSHom.toShHom).app T) :
    letI : MonoidalCategory (DerivedCategory X.Modules) :=
      schemeDerivedMonoidal X
    letI : MonoidalCategory (DerivedCategory Y.Modules) :=
      schemeDerivedMonoidal Y
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    let μ : MonoidalCategory.tensor (DerivedCategory Y.Modules) ⋙ L[f] ⟶
        (L[f].prod L[f]) ⋙ MonoidalCategory.tensor (DerivedCategory X.Modules) :=
      { app := fun z => Functor.OplaxMonoidal.δ (L[f]) z.1 z.2
        naturality := by
          intro z z' g
          exact (Functor.OplaxMonoidal.δ_natural (L[f]) g.1 g.2).symm }
    let νC : MonoidalCategory.tensor (DerivedCategory Y.Modules) ⋙
          CategoryTheory.Functor.id _ ≅
        (CategoryTheory.Functor.id _).prod (CategoryTheory.Functor.id _) ⋙
          Functor.uncurry.obj
            (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
              Y.sheaf) :=
      schemeDerivedTensorComparison Y
    let νD : MonoidalCategory.tensor (DerivedCategory X.Modules) ⋙
          CategoryTheory.Functor.id _ ≅
        (CategoryTheory.Functor.id _).prod (CategoryTheory.Functor.id _) ⋙
          Functor.uncurry.obj
            (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
              X.sheaf) :=
      schemeDerivedTensorComparison X
    Stacks.Cohomology.AbstractKunnethMap.TensorCompat
      (Stacks.Cohomology.AbstractKunnethMap.compTensor νC.hom
        (Stacks.Cohomology.DerivedProjectionFormula.pullbackTensorComparison
          f.toLRSHom.toShHom))
      (Stacks.Cohomology.AbstractKunnethMap.compTensor μ νD.hom) c0.inv := by
  refine Stacks.Cohomology.AbstractKunnethMap.TensorCompat.of_eq ?_
  refine natTrans_ext_of_objects _ (exists_flatKFlat_model Y) ?_
  rintro _ _ ⟨K, hK, rfl⟩ ⟨M, hM, rfl⟩
  exact (tensorCompat_app_flat f c0 hc0 K M hK hM).trans (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
