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
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- One covering piece for Tag 0DUS (`coarseInduced_etale_of_wellNighAffineTarget`):
for any morphism `h : Y' ⟶ Y` and any morphism `c : Y' ⟶ h_M` to a scheme `M`,
for one open substack `O` of `Y'` with a well-nigh affine
presentation by an affine scheme, an affine coarse scheme `Uk` with initial map `wk`,
a comparison map `ek : Uk ⟶ M` compatible with `c` through `o` and `wk`, and the composite
`O → Y` representable étale and stabilizer-preserving, the composite `ek ≫ m` is étale.
That composite is, by initiality of `wk`, the map induced by `O → Y`, hence étale by the
both-well-nigh-affine case (`wellNighAffine_coarseInduced_etale`, Tag 0DUQ). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_piece_etale"]
theorem coarseInduced_etale_of_wellNighAffineTarget_pieceEtale (Y' Y : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) Y)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u}) (hU : IsAffine U)
    (w : StackInGroupoids.Hom Y (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Y (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom Y' (schemeStack M))
    (h : StackInGroupoids.Hom Y' Y)
    (m : M ⟶ U)
    (hm : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom))
      ((h).vcomp w)))
    (O : StackInGroupoids.{u})
    (o : StackInGroupoids.Hom O Y')
    (A : Scheme.{u}) (hA : IsAffine A)
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (Uk : Scheme.{u}) (hUk : IsAffine Uk)
    (wk : StackInGroupoids.Hom O (schemeStack Uk))
    (ek : Uk ⟶ M)
    (ha_fin : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hwinit : ∀ (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom O (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj Uk ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h'))
    (hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o).vcomp c)
      ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)))))
    (hog_et : IsRepresentableWith (HoldsViaSome @Etale) ((o).vcomp h))
    (hog_stab : IsStabilizerPreserving ((o).vcomp h)) :
    Etale (ek ≫ m) := by
  classical
  have eq_of_mod : ∀ {Yt : StackInGroupoids.{u}} {At : AlgSpace.{u}}
      {η θ : StackInGroupoids.Hom Yt (ofAlgSpace At)},
      Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
    intro Yt At η θ hmod
    obtain ⟨μ⟩ := hmod
    apply strongTrans_eq_of_pt
    intro T x
    exact hom_eq At.obj ((μ.app ⟨op T⟩).toNatTrans.app x)
  obtain ⟨mk, hm_et, hm_mod⟩ := wellNighAffine_coarseInduced_etale O Y A V hA hV a v
    ha_fin hv Uk U hUk hU wk w hwinit hw_init ((o).vcomp h) hog_et hog_stab
  have e1 : (o).vcomp c =
      (wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)) :=
    @eq_of_mod _ (AlgSpace.ofScheme.obj M) _ _ hcompat
  have e2 : c.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom) =
      h.vcomp w :=
    @eq_of_mod _ (AlgSpace.ofScheme.obj U) _ _ hm
  have hαβ : yoneda.map ek ≫ (AlgSpace.ofScheme.map m).hom =
      (AlgSpace.ofScheme.map (ek ≫ m)).hom := rfl
  have hchain : (wk).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (ek ≫ m)).hom) =
      ((o).vcomp h).vcomp w := by
    calc ((wk).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (ek ≫ m)).hom) :
          StackInGroupoids.Hom O (ofAlgSpace (AlgSpace.ofScheme.obj U)))
        = ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map ek ≫ (AlgSpace.ofScheme.map m).hom)) :
            StackInGroupoids.Hom O (ofAlgSpace (AlgSpace.ofScheme.obj U))) := by
          rw [hαβ]
      _ = ((wk).vcomp ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom)) :
            StackInGroupoids.Hom O (ofAlgSpace (AlgSpace.ofScheme.obj U))) :=
          congrArg ((wk).vcomp) (@eq_of_mod (schemeStack Uk) (AlgSpace.ofScheme.obj U) _ _
            ⟨(Pseudofunctor.ofPresheafMapComp
            (yoneda.map ek) (AlgSpace.ofScheme.map m).hom).hom.as⟩)
      _ = (((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek))).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom) :
            StackInGroupoids.Hom O (ofAlgSpace (AlgSpace.ofScheme.obj U))) :=
          @eq_of_mod O (AlgSpace.ofScheme.obj U) _ _
            ⟨(Pseudofunctor.StrongTrans.associator (wk)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek))
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom)).inv.as⟩
      _ = (((o).vcomp c).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom) :
            StackInGroupoids.Hom O (ofAlgSpace (AlgSpace.ofScheme.obj U))) :=
          congrArg (·.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map m).hom)) e1.symm
      _ = (((o).vcomp h).vcomp w :
            StackInGroupoids.Hom O (ofAlgSpace (AlgSpace.ofScheme.obj U))) :=
          ((@eq_of_mod O (AlgSpace.ofScheme.obj U) _ _
            ⟨(Pseudofunctor.StrongTrans.associator (o) c
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom)).hom.as⟩).trans
          (congrArg ((o).vcomp) e2)).trans
          (@eq_of_mod O (AlgSpace.ofScheme.obj U) _ _
            ⟨(Pseudofunctor.StrongTrans.associator (o) h w).inv.as⟩)
  have hmod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((wk).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (ek ≫ m)).hom))
      (((o).vcomp h).vcomp w)) := by
    rw [hchain]
    exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
  obtain ⟨d0, -, huniq⟩ := hwinit (AlgSpace.ofScheme.obj U) (((o).vcomp h).vcomp w)
  have hmap_m : AlgSpace.ofScheme.map mk = AlgSpace.ofScheme.map (ek ≫ m) :=
    (huniq _ hm_mod).trans (huniq _ hmod2).symm
  have hm_eq : mk = ek ≫ m :=
    (Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme).map_injective hmap_m
  rw [← hm_eq]
  exact hm_et

end HodgeAtoms.Stack
