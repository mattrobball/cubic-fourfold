module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_atlas_coverage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_clopen
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Compare the ordinary and relative families inside a common target.
Disjointness on the relative side and coverage on finite type tests
give a partition into stacks equivalent to the supplied mixed stacks. -/
theorem verticalFactorPartition {S : Scheme.{0}} {X : StackOver S}
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {ι : Type} {M : ι → StackOver S} (f : ∀ i, StackOver.Hom (M i) X)
    {R G : SchPseudofunctor.{0}} (j : X.X.toSchPseudofunctor ⟶ G) (a : R ⟶ G)
    (Φ : ∀ i, (M i).X.toSchPseudofunctor ⟶ R)
    (hj : ∀ U : Scheme.{0}, (j.app ⟨op U⟩).toFunctor.Full ∧ (j.app ⟨op U⟩).toFunctor.Faithful)
    (ha : ∀ U : Scheme.{0}, (a.app ⟨op U⟩).toFunctor.Full ∧ (a.app ⟨op U⟩).toFunctor.Faithful)
    (hΦ : ∀ i (U : Scheme.{0}), ((Φ i).app ⟨op U⟩).toFunctor.Full ∧
      ((Φ i).app ⟨op U⟩).toFunctor.Faithful)
    (e : ∀ i (U : Scheme.{0}), Nonempty
      (((f i).left.app ⟨op U⟩).toFunctor ⋙ (j.app ⟨op U⟩).toFunctor ≅
        ((Φ i).app ⟨op U⟩).toFunctor ⋙ (a.app ⟨op U⟩).toFunctor))
    (disj : ∀ (U : Scheme.{0}) (_ : U) (i k : ι)
      (y : (M i).X.toSchPseudofunctor.obj ⟨op U⟩) (z : (M k).X.toSchPseudofunctor.obj ⟨op U⟩),
      (((Φ i).app ⟨op U⟩).toFunctor.obj y ≅ ((Φ k).app ⟨op U⟩).toFunctor.obj z) → i = k)
    (cov : ∀ (U : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op U⟩),
      LocallyOfFiniteType (X.str x) → ∀ u : U,
      ∃ (V : Scheme.{0}) (g : V ⟶ U) (v : V) (i : ι) (z : R.obj ⟨op V⟩),
        g v = u ∧ Flat g ∧ LocallyOfFinitePresentation g ∧
        ((Φ i).app ⟨op V⟩).toFunctor.essImage z ∧
        Nonempty ((a.app ⟨op V⟩).toFunctor.obj z ≅ (j.app ⟨op V⟩).toFunctor.obj
          ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x))) :
    ∃ A : ConePresentationPartition X ι, ∀ i,
      ∃ g : StackOver.Hom (M i) ((A.piece i).toStackOver X),
        g.left.IsFiberwiseEquiv ∧ g.left.vcomp ((A.piece i).inclusionOver X).left = (f i).left := by
  let E (i : ι) (U : Scheme.{0}) :
      ((f i).left.app ⟨op U⟩).toFunctor ⋙ (j.app ⟨op U⟩).toFunctor ≅
      ((Φ i).app ⟨op U⟩).toFunctor ⋙ (a.app ⟨op U⟩).toFunctor :=
    (e i U).some
  have ff (i : ι) (U : Scheme.{0}) : ((f i).left.app ⟨op U⟩).toFunctor.Full ∧
      ((f i).left.app ⟨op U⟩).toFunctor.Faithful := by
    have := (hj U).2
    have := (ha U).1
    have := (ha U).2
    have := (hΦ i U).1
    have := (hΦ i U).2
    exact ⟨Functor.Full.of_comp_faithful_iso (E i U), (E i U).faithful_of_comp⟩
  have cov' := finiteTypeAtlasCoverage X hX (𝟙 X.X.toSchPseudofunctor)
    (fun i : ι => (show (M i).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from (f i).left)) (by
      intro U x hx u
      obtain ⟨V,g,v,i,z,hv,hfl,hfp,⟨y,⟨l⟩⟩,⟨r⟩⟩ := cov U x hx u
      have := (hj V).1
      have := (hj V).2
      refine ⟨V,g,v,i,hv,hfl,hfp,((f i).left.mem_localImageSieve_iff _ _).mpr ⟨y,⟨?_⟩⟩⟩
      exact (j.app ⟨op V⟩).toFunctor.preimageIso
        ((E i V).app y ≪≫ (a.app ⟨op V⟩).toFunctor.mapIso l ≪≫ r))
  obtain ⟨loci,fields⟩ := clopenEssentialImages (fun i : ι => (show (M i).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from (f i).left)) ff (by
    rintro U u x i k ⟨y,⟨l⟩⟩ ⟨z,⟨r⟩⟩
    have := (ha U).1
    have := (ha U).2
    exact disj U u i k y z ((a.app ⟨op U⟩).toFunctor.preimageIso
      (((E i U).app y).symm ≪≫ (j.app ⟨op U⟩).toFunctor.mapIso (l ≪≫ r.symm) ≪≫ (E k U).app z))) (by
    intro U x u
    obtain ⟨V,g,v,i,hv,hfl,hfp,h⟩ := cov' U x u
    exact ⟨V,g,v,i,hv,hfl,hfp,((f i).left.mem_localImageSieve_iff _ _).mp h⟩)
  exact conePartitionOfEssentialImages f (fun i U => (ff i U.as.unop).1)
    (fun i U => (ff i U.as.unop).2) loci fields

end HodgeAtoms.Stack
