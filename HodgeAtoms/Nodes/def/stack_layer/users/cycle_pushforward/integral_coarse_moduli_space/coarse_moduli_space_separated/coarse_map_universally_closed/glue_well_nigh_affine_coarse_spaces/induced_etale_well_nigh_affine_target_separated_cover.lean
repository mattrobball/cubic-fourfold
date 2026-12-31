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
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Separated cover for Tag 0DUS (`coarseInduced_etale_of_wellNighAffineTarget`): in the
setting of that lemma, the pullback scheme `P = Y' ×_Y V` of the well-nigh affine
presentation of `Y` along `h` exists as a scheme, with `gP : P ⟶ V` separated (the base
change of the separated representable `h`), the composite `pP : P ⟶ M` induced by
`P → Y' → M` is surjective and universally closed, the map `q : V ⟶ U` induced by the
presentation and the coarse map of `Y` is separated, and `pP ≫ m = gP ≫ q`. This is the
input to the separatedness conclusion in the proof of Stacks Project Tag 0DUS:
separatedness of `m` then descends along the surjective universally closed `pP`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_separated_cover"]
theorem coarseInduced_etale_of_wellNighAffineTarget_separatedCover (Y' Y : StackInGroupoids.{u})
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
    (hc_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Y' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (h : StackInGroupoids.Hom Y' Y)
    (hh_et : IsRepresentableWith (HoldsViaSome @Etale) h)
    (hh_sep : IsRepresentableWith IsSeparatedHom h)
    (hh_stab : IsStabilizerPreserving h)
    (m : M ⟶ U)
    (hm : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom))
      ((h).vcomp w))) :
    ∃ (P : Scheme.{u}) (pP : P ⟶ M) (gP : P ⟶ V) (q : V ⟶ U),
      Surjective pP ∧ UniversallyClosed pP ∧ IsSeparated gP ∧ IsSeparated q ∧
      pP ≫ m = gP ≫ q := by
  classical
  obtain ⟨P, gP, a, hgPet, hgPsep, hva, _hrep, hsquare⟩ :=
    coarseInduced_etale_of_wellNighAffineTarget_separatedCover_pullback Y' Y V hV v hv h
      hh_et hh_sep
  obtain ⟨q, hmodq⟩ := schemeStackStrongTrans_exists_yonedaMap (v.vcomp w)
  have hqsep : IsSeparated q := by
    haveI := hV
    haveI := hU
    infer_instance
  obtain ⟨pP, hmodp⟩ := schemeStackStrongTrans_exists_yonedaMap (a.vcomp c)
  obtain ⟨hpPsurj, hpPuc⟩ :=
    coarseInduced_etale_of_wellNighAffineTarget_separatedCover_atlas Y' P a hva V hV gP
      hgPet hgPsep M c hc_init pP hmodp
  obtain ⟨Γsq⟩ := hsquare
  obtain ⟨Γq⟩ := hmodq
  obtain ⟨Γp⟩ := hmodp
  obtain ⟨Γm⟩ := hm
  rw [AlgSpace.ofScheme_map_hom] at Γm
  obtain ⟨Γp_rev⟩ := strongTransModification_symm_ofPresheaf
    (B := (schemeStack M).toSchPseudofunctor) Γp
  have step1 : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map pP)).vcomp (ofPresheafHom (yoneda.map m)))
      ((a.vcomp c).vcomp (ofPresheafHom (yoneda.map m))) :=
    (Pseudofunctor.StrongTrans.whiskerRight ⟨Γp_rev⟩
      (ofPresheafHom (yoneda.map m))).as
  have step2 : Pseudofunctor.StrongTrans.Modification
      ((a.vcomp c).vcomp (ofPresheafHom (yoneda.map m)))
      (a.vcomp (c.vcomp (ofPresheafHom (yoneda.map m)))) :=
    (Pseudofunctor.StrongTrans.associator a c
      (ofPresheafHom (yoneda.map m))).hom.as
  have step3 : Pseudofunctor.StrongTrans.Modification
      (a.vcomp (c.vcomp (ofPresheafHom (yoneda.map m))))
      (a.vcomp (h.vcomp w)) :=
    (Pseudofunctor.StrongTrans.whiskerLeft a ⟨Γm⟩).as
  have step4 : Pseudofunctor.StrongTrans.Modification
      (a.vcomp (h.vcomp w)) ((a.vcomp h).vcomp w) :=
    (Pseudofunctor.StrongTrans.associator a h w).inv.as
  have step5 : Pseudofunctor.StrongTrans.Modification
      ((a.vcomp h).vcomp w)
      (((ofPresheafHom (yoneda.map gP)).vcomp v).vcomp w) :=
    (Pseudofunctor.StrongTrans.whiskerRight ⟨Γsq⟩ w).as
  have step6 : Pseudofunctor.StrongTrans.Modification
      (((ofPresheafHom (yoneda.map gP)).vcomp v).vcomp w)
      ((ofPresheafHom (yoneda.map gP)).vcomp (v.vcomp w)) :=
    (Pseudofunctor.StrongTrans.associator (ofPresheafHom (yoneda.map gP)) v w).hom.as
  have step7 : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map gP)).vcomp (v.vcomp w))
      ((ofPresheafHom (yoneda.map gP)).vcomp
        (ofPresheafHom (yoneda.map q))) :=
    (Pseudofunctor.StrongTrans.whiskerLeft (ofPresheafHom (yoneda.map gP)) ⟨Γq⟩).as
  have Γtot : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map pP)).vcomp (ofPresheafHom (yoneda.map m)))
      ((ofPresheafHom (yoneda.map gP)).vcomp
        (ofPresheafHom (yoneda.map q))) :=
    step1.vcomp (step2.vcomp (step3.vcomp (step4.vcomp (step5.vcomp (step6.vcomp step7)))))
  have comp1 : Pseudofunctor.StrongTrans.Modification
      (ofPresheafHom (yoneda.map pP ≫ yoneda.map m))
      ((ofPresheafHom (yoneda.map pP)).vcomp (ofPresheafHom (yoneda.map m))) :=
    (Pseudofunctor.ofPresheafMapComp _ _).hom.as
  have comp2 : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map gP)).vcomp
        (ofPresheafHom (yoneda.map q)))
      (ofPresheafHom (yoneda.map gP ≫ yoneda.map q)) :=
    (Pseudofunctor.ofPresheafMapComp _ _).inv.as
  have hpresh : yoneda.map pP ≫ yoneda.map m =
      yoneda.map gP ≫ yoneda.map q :=
    Pseudofunctor.eq_of_ofPresheafMap_modification (comp1.vcomp (Γtot.vcomp comp2))
  have hsch : pP ≫ m = gP ≫ q := by
    have h2 : yoneda.map (pP ≫ m) = yoneda.map (gP ≫ q) := by
      rw [Functor.map_comp, Functor.map_comp]
      exact hpresh
    have h3 : (yoneda.map (pP ≫ m)).app (Opposite.op P) (𝟙 P) =
        (yoneda.map (gP ≫ q)).app (Opposite.op P) (𝟙 P) := by
      rw [h2]
    simpa using h3
  exact ⟨P, pP, gP, q, hpPsurj, hpPuc, hgPsep, hqsep, hsch⟩

end HodgeAtoms.Stack
