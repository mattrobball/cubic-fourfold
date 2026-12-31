module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_point_local_lift_of_geometric_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_point_local_lift_of_geometric_locus
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The local lift for the backward direction of the point characterisation, deduced
from its geometric case: given the pairwise coarse scheme `M i j` as in
`relation_chart_point_local_lift`, and assuming that over every geometric point of
`T` the point `r` lifts after a field extension to an object of `W j` over the
pullback of `f i zᵢ` with coarse point the pullback of `uⱼ`, there is an étale
surjective morphism `p : Z ⟶ T` and such an object over `Z`. Route: representability
of `f j` by étale algebraic spaces applied to the map `T ⟶ X` given by `zᵢ` gives an
algebraic space `S` étale over `T` whose points over a scheme are objects of `W j`
over the pullback of `f i zᵢ`, with a map `S ⟶ M i j` induced by `c` on pairs; the
locus of `S` where this map agrees with `r` composed with `S ⟶ T` is open (the
diagonal of the étale map `mi` is an open immersion and the two maps already agree
after `mi`), still étale over `T`, with the required coarse point by the triangle
compatibility for `c` and `mj`; the geometric hypothesis says this locus maps
surjectively to `T` on geometric points, hence surjectively; an étale presentation
of the locus by a scheme `Z` is then étale and surjective over `T` and carries the
required object. The representing scheme with its geometric lift is
`..._local_lift_of_geometric_rep`; cutting out the locus is
`..._local_lift_of_geometric_locus`; the object and its coarse point then pull
back along the locus inclusion. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_point_local_lift_of_geometric"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_ofGeometric (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (c : ∀ i j, Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (hEt : ∀ i j, Etale (mi i j) ∧ Etale (mj i j))
    (hInit : ∀ i j (A : AlgSpace.{u})
      (ψ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c i j).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ))
    (hTriI : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))
    (hTriJ : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))))
    (hGeo : ∀ (i j : I) (T : Scheme.{u})
      (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j) (r : T ⟶ M i j),
      r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) →
      r ≫ mj i j = uⱼ →
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ T),
        ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
          letI := instFL
          letI := instAlgL
          ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
            (zⱼ : (W j).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩),
            Nonempty (((f j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj zⱼ ≅
              (X.toSchPseudofunctor.map (ι ≫ t).op.toLoc).toFunctor.obj
                (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)) ∧
            pt (yoneda.obj (U j))
                (((w j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj zⱼ) =
              (ι ≫ t) ≫ uⱼ) :
    ∀ (i j : I) (T : Scheme.{u})
      (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j) (r : T ⟶ M i j),
      r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) →
      r ≫ mj i j = uⱼ →
      ∃ (Z : Scheme.{u}) (p : Z ⟶ T), Etale p ∧ Surjective p ∧
        ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op Z⟩)
          (_e : ((f j).app ⟨op Z⟩).toFunctor.obj zⱼ ≅
            (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
              (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)),
          pt (yoneda.obj (U j)) (((w j).app ⟨op Z⟩).toFunctor.obj zⱼ) = p ≫ uⱼ := by
  intro i j T zᵢ uⱼ r hri hrj
  obtain ⟨Z0, p0, σ, zⱼ0, hp0, ⟨e0⟩, hσi, hσj, hgeo0⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_ofGeometric_rep X hX W hW V
      hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ hGeo i j T
      zᵢ uⱼ r hri hrj
  have hmi_eq : σ ≫ mi i j = (p0 ≫ r) ≫ mi i j := by
    rw [hσi]
    simp only [Category.assoc, hri]
  obtain ⟨Z, q, hp_et, hp_surj, hq⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_ofGeometric_locus hp0
      (hEt i j).1 hmi_eq hgeo0
  refine ⟨Z, q ≫ p0, hp_et, hp_surj,
    ((W j).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj zⱼ0, ?_, ?_⟩
  · exact (Cat.Hom.toNatIso ((f j).naturality q.op.toLoc)).app zⱼ0 ≪≫
      ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor).mapIso e0 ≪≫
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp p0.op.toLoc q.op.toLoc)).app
        (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)).symm
  · have hpt : pt (yoneda.obj (U j))
        (((w j).app ⟨op Z⟩).toFunctor.obj
          (((W j).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj zⱼ0)) =
        q ≫ pt (yoneda.obj (U j)) (((w j).app ⟨op Z0⟩).toFunctor.obj zⱼ0) :=
      hom_eq (yoneda.obj (U j)) (((w j).naturality q.op.toLoc).hom.toNatTrans.app zⱼ0)
    calc pt (yoneda.obj (U j))
          (((w j).app ⟨op Z⟩).toFunctor.obj
            (((W j).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj zⱼ0))
        = q ≫ pt (yoneda.obj (U j)) (((w j).app ⟨op Z0⟩).toFunctor.obj zⱼ0) := hpt
      _ = q ≫ (σ ≫ mj i j) := by rw [hσj]
      _ = (q ≫ σ) ≫ mj i j := (Category.assoc _ _ _).symm
      _ = ((q ≫ p0) ≫ r) ≫ mj i j := by rw [hq]
      _ = (q ≫ p0) ≫ uⱼ := by simp only [Category.assoc, hrj]

end HodgeAtoms.Stack
