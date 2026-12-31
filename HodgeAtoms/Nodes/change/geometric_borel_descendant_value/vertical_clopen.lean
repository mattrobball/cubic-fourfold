module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_partition
import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Disjoint fully faithful images that cover locally in the fppf topology
are clopen on every test and partition the objects over fields. -/
theorem clopenEssentialImages {ι : Type} {F : ι → SchPseudofunctor.{0}}
    {G : SchPseudofunctor.{0}} [G.IsPrestack Scheme.fppfTopology]
    [∀ i, (F i).IsStack Scheme.fppfTopology] (a : ∀ i, F i ⟶ G)
    (ff : ∀ i (U : Scheme.{0}), ((a i).app ⟨op U⟩).toFunctor.Full ∧
      ((a i).app ⟨op U⟩).toFunctor.Faithful)
    (disj : ∀ (U : Scheme.{0}) (_ : U) (x : G.obj ⟨op U⟩) (i j : ι),
      ((a i).app ⟨op U⟩).toFunctor.essImage x →
      ((a j).app ⟨op U⟩).toFunctor.essImage x → i = j)
    (cov : ∀ (U : Scheme.{0}) (x : G.obj ⟨op U⟩) (u : U),
      ∃ (V : Scheme.{0}) (f : V ⟶ U) (v : V) (i : ι), f v = u ∧ Flat f ∧
        LocallyOfFinitePresentation f ∧ ((a i).app ⟨op V⟩).toFunctor.essImage
          ((G.map f.op.toLoc).toFunctor.obj x)) :
    (∀ i (U : Scheme.{0}) (x : G.obj ⟨op U⟩),
      ∃ W : U.Opens, IsClosed (W : Set U) ∧ ∀ (V : Scheme.{0}) (g : V ⟶ U),
        ((a i).app ⟨op V⟩).toFunctor.essImage
          ((G.map g.op.toLoc).toFunctor.obj x) ↔ ∀ v : V, g v ∈ W) ∧
    (∀ U : Scheme.{0}, IsSpecOfField U → ∀ x : G.obj ⟨op U⟩,
      ∃! i, ((a i).app ⟨op U⟩).toFunctor.essImage x) := by
  classical
  choose B f b L eq fl fp mem using cov
  have lift (U : Scheme.{0}) (x : G.obj ⟨op U⟩) (u : U) :
      (a (L U x u)).localImageSieve x (f U x u) :=
    ((a _).mem_localImageSieve_iff _ _).mpr (mem U x u)
  have label (U : Scheme.{0}) (x : G.obj ⟨op U⟩) (V : Scheme.{0}) (g : V ⟶ U)
      (v : V) (i : ι) (hi : (a i).localImageSieve x g) : L U x (g v) = i := by
    let u := g v
    let t := f U x u
    obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (b U x u) v (eq U x u)
    have h : (a (L U x u)).localImageSieve x t := lift U x u
    have h' := (a (L U x u)).localImageSieve x |>.downward_closed h (pullback.fst t g)
    rw [pullback.condition] at h'
    exact disj _ z _ _ _ (((a (L U x u)).mem_localImageSieve_iff x _).mp h')
      (((a i).mem_localImageSieve_iff x _).mp
        (((a i).localImageSieve x).downward_closed hi (pullback.snd t g)))
  have test (U : Scheme.{0}) (x : G.obj ⟨op U⟩) (i : ι) :
      ((a i).app ⟨op U⟩).toFunctor.essImage x ↔ ∀ u : U, L U x u = i := by
    refine ⟨fun h u => label U x U (𝟙 U) u i (((a i).id_mem_localImageSieve_iff x).mpr h),?_⟩
    intro h
    let R := (a i).localImageSieve x
    have hR : R ∈ Scheme.fppfTopology U := by
      have hc : Presieve.ofArrows (B U x) (f U x) ∈ Scheme.fppfPrecoverage U :=
        (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr
          ⟨fun u => ⟨u,b U x u,eq U x u⟩,fun u => ⟨fl U x u,fp U x u⟩⟩
      refine Scheme.fppfTopology.superset_covering ((Sieve.generate_le_iff _ _).mpr ?_)
        (Precoverage.generate_mem_toGrothendieck hc)
      rintro _ _ ⟨u⟩
      have hl := lift U x u
      rw [h u] at hl
      exact hl
    have := ((F i).isStackFor' R hR).essSurj
    exact (a i).mem_essImage_of_toDescentData _
      (fun W => by
        have := (ff i W).1
        have := (ff i W).2
        exact Functor.FullyFaithful.ofFullyFaithful _)
      (G.isPrestackFor' R hR).fullyFaithful x (fun j => ((a i).mem_localImageSieve_iff x _).mp j.property)
  constructor
  · intro i U x
    have ho (p : ι → Prop) : IsOpen {u : U | p (L U x u)} := by
      apply isOpen_iff_forall_mem_open.mpr
      intro u hu
      have := fl U x u
      have := fp U x u
      refine ⟨Set.range (f U x u),?_,(f U x u).isOpenMap.isOpen_range,⟨_,eq U x u⟩⟩
      rintro _ ⟨v,rfl⟩
      change p (L U x (f U x u v))
      rw [label U x _ _ v _ (lift U x u)]
      exact hu
    refine ⟨⟨_,ho (· = i)⟩,isOpen_compl_iff.mp (ho (· ≠ i)),?_⟩
    intro V g
    rw [test]
    apply forall_congr'
    intro v
    let y := (G.map g.op.toLoc).toFunctor.obj x
    let t := f V y v
    obtain ⟨r,⟨e⟩⟩ := mem V y v
    have h : (a (L V y v)).localImageSieve x (t ≫ g) := by
      apply ((a _).mem_localImageSieve_iff _ _).mpr
      exact ⟨r,⟨e ≪≫ ((Cat.Hom.toNatIso (G.mapComp' g.op.toLoc t.op.toLoc
        (t ≫ g).op.toLoc)).app x).symm⟩⟩
    have hl := label U x _ _ (b V y v) _ h
    change L U x (g (f V y v (b V y v))) = _ at hl
    rw [eq] at hl
    change L V y v = i ↔ L U x (g v) = i
    rw [hl]
  · intro U hU x
    obtain ⟨hs,⟨u⟩⟩ := isSpecOfField_subsingleton hU
    exact ⟨L U x u,(test U x _).mpr (fun v => congrArg (L U x) (hs.elim v u)),
      fun j hj => ((test U x j).mp hj u).symm⟩

end HodgeAtoms.Stack
