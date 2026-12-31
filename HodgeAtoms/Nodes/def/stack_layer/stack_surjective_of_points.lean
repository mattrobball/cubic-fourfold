module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representable étale morphism of stacks in groupoids whose map on stack points is
surjective is representable with the surjective property: for each test object the
étale chart supplied by the étale hypothesis is already surjective, because every point
of the test scheme is hit, via a common field-valued point supplied by surjectivity on
stack points and exactness of stack points, by a lift through an étale presentation of
the representing space. -/
@[blueprint "stack_surjective_of_points"]
theorem isRepresentableWithSurjective_of_etale_stackPointsMap_surjective
    {Y X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hPoints : Function.Surjective (stackPointsMap g)) :
    IsRepresentableWith (HoldsViaSome @Surjective) g := by
  refine ⟨hEtale.1, hEtale.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hEtale.2.2 T t
  obtain ⟨π, _hπetale⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨π, ?_⟩⟩
  -- The chart map of the chosen presentation.
  set u : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hu
  have hu_map : yoneda.map u = π.a ≫ R.toBase := yoneda.map_preimage _
  -- It remains to show `u` is surjective.
  have hspec_pt : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    rintro S ⟨K, hK, ⟨eS⟩⟩
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
  have hspec_sub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S := by
    rintro S ⟨K, hK, ⟨eS⟩⟩
    let : Field K := hK.toField
    refine ⟨fun x y => ?_⟩
    have hinj : Function.Injective eS.hom.base :=
      Function.LeftInverse.injective (g := eS.inv.base) fun z => by
        change (eS.hom ≫ eS.inv).base z = z
        rw [eS.hom_inv_id]; rfl
    apply hinj
    have hbot : ∀ P : PrimeSpectrum K, P.asIdeal = ⊥ := fun P => by
      rw [eq_bot_iff]
      intro r hr
      by_contra hr0
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr (isUnit_iff_ne_zero.mpr hr0))
    exact PrimeSpectrum.ext ((hbot (eS.hom.base x)).trans (hbot (eS.hom.base y)).symm)
  constructor
  intro x
  -- A geometric point over `x`, from an algebraic closure of its residue field.
  let Ω : Type u := AlgebraicClosure ↥(T.residueField x)
  let τ : Spec (.of Ω) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(T.residueField x) Ω)) ≫
      T.fromSpecResidueField x
  have hτx : τ default = x := by
    show (Spec.map (CommRingCat.ofHom (algebraMap ↥(T.residueField x) Ω)) ≫
      T.fromSpecResidueField x) default = x
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  let hΩspec : IsSpecOfField (Spec (.of Ω)) :=
    IsSpecOfField.ofSpec (.of Ω) (Field.toIsField _)
  let xΩ : X.toSchPseudofunctor.obj (.mk (op (Spec (.of Ω)))) :=
    (t.app (.mk (op (Spec (.of Ω))))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ T)) from ⟨⟨τ⟩⟩)
  obtain ⟨pY, hpY⟩ := hPoints
    (Quot.mk _ ⟨Spec (.of Ω), hΩspec, xΩ⟩ : StackPoints X)
  obtain ⟨aY, rfl⟩ := Quot.exists_rep pY
  obtain ⟨S, hS, y0⟩ := aY
  rw [stackPointsMap_mk] at hpY
  obtain ⟨L, hL, i, j, ⟨eX⟩⟩ := stackPoints_exact.mp hpY
  -- The object of the 2-fibre product over `L` given by the two pulled-back objects.
  have hsndobj : ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ T)) from ⟨⟨τ⟩⟩) =
      (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨j ≫ τ⟩⟩) := by
    apply pt_injective (P := yoneda.obj T)
    have hpt : pt (yoneda.obj T)
          (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ T)) from ⟨⟨τ⟩⟩)) =
        (yoneda.obj T).map j.op
          (pt (yoneda.obj T)
            (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ T)) from ⟨⟨τ⟩⟩)) :=
      pt_map (yoneda.obj T) j _
    exact hpt
  have e' : (g.app (.mk (op L))).toFunctor.obj
        ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y0) ≅
      (t.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨j ≫ τ⟩⟩) :=
    (Cat.Hom.toNatIso (g.naturality i.op.toLoc)).app y0 ≪≫ eX ≪≫
      (Cat.Hom.toNatIso (t.naturality j.op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ T)) from ⟨⟨τ⟩⟩) ≪≫
      eqToIso (congrArg (t.app (.mk (op L))).toFunctor.obj hsndobj)
  let cL : CategoryTheory.Limits.CategoricalPullback (g.app (.mk (op L))).toFunctor
      (t.app (.mk (op L))).toFunctor :=
    ⟨(Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y0,
      show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨j ≫ τ⟩⟩, e'⟩
  let rL : R.space.obj (op L) := R.pointOf cL
  have hrLbase : R.toBase.app (op L) rL = j ≫ τ := by
    obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf rL) (d := cL)).mp
      (R.pointOf_objOf rL)
    have hsnd : pt (yoneda.obj T) (R.objOf rL).snd = pt (yoneda.obj T) cL.snd :=
      hom_eq (yoneda.obj T) e.hom.snd
    rw [SpaceRep.toBase_app]
    exact hsnd
  -- Base change the representing point to an algebraically closed field over `L`.
  obtain ⟨ptL⟩ := hspec_pt hL
  let ρ : Spec (.of (AlgebraicClosure ↥(L.residueField ptL))) ⟶ L :=
    Spec.map (CommRingCat.ofHom
      (algebraMap ↥(L.residueField ptL) (AlgebraicClosure ↥(L.residueField ptL)))) ≫
      L.fromSpecResidueField ptL
  have hρpt : ρ default = ptL := by
    show (Spec.map (CommRingCat.ofHom
      (algebraMap ↥(L.residueField ptL) (AlgebraicClosure ↥(L.residueField ptL)))) ≫
      L.fromSpecResidueField ptL) default = ptL
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  let rΩ' : R.space.obj (op (Spec (.of (AlgebraicClosure ↥(L.residueField ptL))))) :=
    R.space.map ρ.op rL
  have hrbaseΩ' : R.toBase.app
        (op (Spec (.of (AlgebraicClosure ↥(L.residueField ptL))))) rΩ' = ρ ≫ (j ≫ τ) := by
    have hnat := R.toBase.naturality_apply ρ.op rL
    rw [hrLbase] at hnat
    exact hnat
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint
    (AlgebraicClosure ↥(L.residueField ptL)) π rΩ'
  have hwu : w ≫ u = ρ ≫ (j ≫ τ) := by
    have h := congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj T =>
      φ.app (op (Spec (.of (AlgebraicClosure ↥(L.residueField ptL))))) w) hu_map
    simp only [NatTrans.comp_app, CategoryTheory.ConcreteCategory.comp_apply] at h
    rw [hw] at h
    have hleft : (yoneda.map u).app
        (op (Spec (.of (AlgebraicClosure ↥(L.residueField ptL))))) w = w ≫ u := rfl
    rw [hleft] at h
    exact h.trans hrbaseΩ'
  refine ⟨w default, ?_⟩
  have heval : u (w default) = (ρ ≫ (j ≫ τ)) default := by
    rw [← hwu]
    rfl
  rw [heval]
  simp only [Scheme.Hom.comp_apply, hρpt]
  have hsubΩ : Subsingleton (Spec (.of Ω)) := hspec_sub hΩspec
  have hj : j ptL = default := @Subsingleton.elim _ hsubΩ _ _
  rw [hj]
  exact hτx

end HodgeAtoms.Stack
