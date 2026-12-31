module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import StacksCore.Algebra.Homology.QuasiIso
import StacksFrontier.Algebra.Homology.DerivedCategory.HomToInjectiveSingle

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

namespace HodgeAtoms.Stack

universe w w'

/-- For an exact family inducing bijections from Hom sets to products of Hom sets
and preserving K-injectives, componentwise derived isomorphisms glue. -/
theorem exists_iso_of_jointlyFullyFaithful
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    [TauCeti.HasKInjectiveResolutions C]
    {I : Type*} {D : I → Type*} [∀ i, Category* (D i)] [∀ i, Abelian (D i)]
    [∀ i, HasDerivedCategory.{w'} (D i)]
    (F : ∀ i, C ⥤ D i) [∀ i, (F i).Additive]
    [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    (ff : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => fun i => (F i).map f))
    (hk : ∀ i (K : CochainComplex C ℤ) [K.IsKInjective],
      CochainComplex.IsKInjective (((F i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (P : CochainComplex C ℤ) (Z : DerivedCategory C)
    (h : ∀ i, Nonempty ((F i).mapDerivedCategory.obj (Q.obj P) ≅
      (F i).mapDerivedCategory.obj Z)) :
    Nonempty (Z ≅ Q.obj P) := by
  have detect : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, IsIso ((F i).map f)) → IsIso f := by
    intro X Y f hf
    obtain ⟨g, hg⟩ := (ff Y X).surjective (fun i => inv ((F i).map f))
    refine ⟨g, (ff _ _).injective (funext fun i => ?_), (ff _ _).injective (funext fun i => ?_)⟩
    · exact ((F i).map_comp f g).trans ((congrArg ((F i).map f ≫ ·) (congrFun hg i)).trans
        ((IsIso.hom_inv_id _).trans ((F i).map_id _).symm))
    · exact ((F i).map_comp g f).trans ((congrArg (· ≫ (F i).map f) (congrFun hg i)).trans
        ((IsIso.inv_hom_id _).trans ((F i).map_id _).symm))
  obtain ⟨K, q, hq, hK⟩ := TauCeti.HasKInjectiveResolutions.exists_quasiIso_isKInjective
    (Q.objPreimage Z)
  let e : Z ≅ Q.obj K := (Q.objObjPreimageIso Z).symm ≪≫ asIso (Q.map q)
  let L := fun i => (F i).mapHomologicalComplex (ComplexShape.up ℤ)
  have lift : ∀ i, ∃ u : (L i).obj P ⟶ (L i).obj K, QuasiIso u := by
    intro i
    have : CochainComplex.IsKInjective ((L i).obj K) := hk i K
    obtain ⟨t⟩ := h i
    let s : Q.obj ((L i).obj P) ≅ Q.obj ((L i).obj K) :=
      ((F i).mapDerivedCategoryFactors.app P).symm ≪≫ t ≪≫
        (F i).mapDerivedCategory.mapIso e ≪≫ (F i).mapDerivedCategoryFactors.app K
    obtain ⟨u, hu⟩ := Stacks.DerivedCategory.Q_map_surjective_of_isKInjective _ _ s.hom
    exact ⟨u, (isIso_Q_map_iff_quasiIso (D i) u).mp (by rw [hu]; infer_instance)⟩
  choose u hu using lift
  choose f hf using fun n => (ff (P.X n) (K.X n)).surjective (fun i => (u i).f n)
  have hfi : ∀ n i, (F i).map (f n) = (u i).f n := fun n i => congrFun (hf n) i
  let g : P ⟶ K :=
    { f := f
      comm' := by
        intro m n hmn
        apply (ff _ _).injective
        funext i
        change (F i).map (_ ≫ _) = (F i).map (_ ≫ _)
        rw [Functor.map_comp, Functor.map_comp, hfi, hfi]
        exact (u i).comm m n }
  have hg : QuasiIso g := by
    apply (Stacks.quasiIso_iff_isIso_homologyMap g).mpr
    intro n
    apply detect
    intro i
    have hgi : (L i).map g = u i := by
      ext m
      exact hfi m i
    apply (NatIso.isIso_map_iff
      ((F i).mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℤ) n) g).mp
    change IsIso (HomologicalComplex.homologyMap ((L i).map g) n)
    rw [hgi]
    exact (Stacks.quasiIso_iff_isIso_homologyMap _).mp (hu i) n
  exact ⟨e ≪≫ (asIso (Q.map g)).symm⟩

end HodgeAtoms.Stack
