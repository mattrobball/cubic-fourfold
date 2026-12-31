module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.clopen_invariance
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.etale_cover_hom_ext
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.piece_open_cover
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- Let `g : P ⟶ X` be a map of Deligne-Mumford stacks and `q : T ⟶ P` a map whose composite with
`g` factors through `j : Z ⟶ X`. If an endomorphism `φ` pulls back to `1`, respectively `0`, on `Z`,
then the conjugate by any isomorphism of its pullback to `P` pulls back to `1`, respectively `0`,
on `T`. -/
theorem modulePullback_conj_endomorphism
    {P X Z T : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (hZ : IsDeligneMumford Z) (hT : IsDeligneMumford T)
    (g : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom T P)
    (j : StackInGroupoids.Hom Z X) (r : StackInGroupoids.Hom T Z) (h : r.vcomp j = q.vcomp g)
    {A : DifferentialStackModules X} {B : DifferentialStackModules P} (φ : A ⟶ A)
    (ε : B ≅ (dmModulePullback g hX hP).obj A) :
    ((dmModulePullback j hX hZ).map φ = 𝟙 _ →
      (dmModulePullback q hP hT).map
        (ε.hom ≫ (dmModulePullback g hX hP).map φ ≫ ε.inv) = 𝟙 _) ∧
    ((dmModulePullback j hX hZ).map φ = 0 →
      (dmModulePullback q hP hT).map
        (ε.hom ≫ (dmModulePullback g hX hP).map φ ≫ ε.inv) = 0) := by
  let Q := dmModulePullback q hP hT
  let J := dmModulePullback j hX hZ
  let R := dmModulePullback r hZ hT
  let e' : J ⋙ R ≅ dmModulePullback g hX hP ⋙ Q :=
    dmModulePullbackComp r j hT hZ hX ≪≫ dmModulePullbackCongr hX hT h ≪≫
      (dmModulePullbackComp q g hT hP hX).symm
  have hR : R.Additive := dmModulePullback_additive r hZ hT
  have hQ : Q.Additive := dmModulePullback_additive q hP hT
  have hnat : R.map (J.map φ) ≫ e'.hom.app A =
      e'.hom.app A ≫ Q.map ((dmModulePullback g hX hP).map φ) := e'.hom.naturality φ
  change (J.map φ = 𝟙 _ → Q.map _ = 𝟙 _) ∧ (J.map φ = 0 → Q.map _ = 0)
  constructor
  · intro h1
    have h2 : Q.map ((dmModulePullback g hX hP).map φ) = 𝟙 _ := by
      rw [h1, R.map_id, Category.id_comp] at hnat
      exact (cancel_epi (e'.hom.app A)).mp (hnat.symm.trans (Category.comp_id _).symm)
    rw [Q.map_comp, Q.map_comp, h2, Category.id_comp, ← Q.map_comp, ε.hom_inv_id, Q.map_id]
  · intro h0
    have h2 : Q.map ((dmModulePullback g hX hP).map φ) = 0 := by
      rw [h0, R.map_zero, zero_comp] at hnat
      exact (cancel_epi (e'.hom.app A)).mp (hnat.symm.trans comp_zero.symm)
    rw [Q.map_comp, Q.map_comp, h2, zero_comp, comp_zero]

/-- Two endomorphisms conjugate under an isomorphism are intertwined by it. -/
theorem commutes_of_conj_eq {D : Type*} [Category* D] {A B : D} (f : A ⟶ A) (g : B ⟶ B) (e : A ≅ B)
    (h : (Iso.refl A).hom ≫ f ≫ (Iso.refl A).inv = e.hom ≫ g ≫ e.inv) :
    f ≫ e.hom = e.hom ≫ g := by
  rw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id] at h
  rw [h, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Let a group scheme with geometrically connected fibres act on a Deligne-Mumford stack with a
finite clopen partition. An endomorphism of a sheaf of modules which is `1` or `0` on every piece
commutes with every isomorphism between the two pullbacks of the sheaf along the projection and the
action. -/
theorem connectedGroup_piece_endomorphism_equivariant
    {S : Scheme.{0}} (G : Over S) [GrpObj G] [GeometricallyConnected G.hom]
    {M : StackOver S} (hM : IsSeparatedDMFiniteType M)
    (act : DmStackGroupAction (G := G) M.X M.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G M).X)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ i : Fin k, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
    {A : DifferentialStackModules M.X}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G M) hM.1 hGX).obj A ≅
      (dmModulePullback act.smul hM.1 hGX).obj A)
    (φ : A ⟶ A)
    (hφ : ∀ j : Fin k, (potPiecePullback hM part hPiece j).map φ = 𝟙 _ ∨
      (potPiecePullback hM part hPiece j).map φ = 0) :
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor G M) hM.1 hGX).map φ ≫ lin.hom =
      lin.hom ≫ (dmModulePullback act.smul hM.1 hGX).map φ := by
  let P := (groupSchemeActionProduct G M).X
  let pr : StackInGroupoids.Hom P M.X := groupSchemeActionProjectionPseudofunctor G M
  obtain ⟨W, a, haE, haS⟩ := hGX.exists_etale_atlas
  obtain ⟨V, hV, hVpr⟩ := exists_opens_cover_over_pieces part W (a.vcomp pr)
  refine commutes_of_conj_eq _ _ lin
    (modulePullback_hom_ext_of_etale_cover hGX a haE haS V hV _ _ fun j => ?_)
  let q : StackInGroupoids.Hom (schemeStack (V j).toScheme) P := (schemeStackMap (V j).ι).vcomp a
  have hpr : ∀ T z, (part.piece j).objects.prop T (((q.vcomp pr).app T).toFunctor.obj z) := hVpr j
  have hact : ∀ T z,
      (part.piece j).objects.prop T (((q.vcomp act.smul).app T).toFunctor.obj z) := by
    rintro ⟨⟨T⟩⟩ z
    exact (connectedGroup_piece_invariant G act part j T ((q.app ⟨op T⟩).toFunctor.obj z)).mp
      (hpr ⟨op T⟩ z)
  have := (part.piece j).isClosedUnderMapObj
  have h₁ := modulePullback_conj_endomorphism hGX hM.1 (hPiece j).1
    (schemeStack_isDeligneMumford _) pr q ((part.piece j).inclusionOver M).left
    (ClosedSubstack.lift (part.piece j) (q.vcomp pr) hpr)
    (ClosedSubstack.lift_comp_inclusion (part.piece j) (q.vcomp pr) hpr) φ (Iso.refl _)
  have h₂ := modulePullback_conj_endomorphism hGX hM.1 (hPiece j).1
    (schemeStack_isDeligneMumford _) act.smul q ((part.piece j).inclusionOver M).left
    (ClosedSubstack.lift (part.piece j) (q.vcomp act.smul) hact)
    (ClosedSubstack.lift_comp_inclusion (part.piece j) (q.vcomp act.smul) hact) φ lin
  have hdef : potPiecePullback hM part hPiece j =
      dmModulePullback ((part.piece j).inclusionOver M).left hM.1 (hPiece j).1 :=
    (dmModulePullback_def _ _ _).symm
  have hφj := hφ j
  rw [hdef] at hφj
  rcases hφj with h | h
  · exact (h₁.1 h).trans (h₂.1 h).symm
  · exact (h₁.2 h).trans (h₂.2 h).symm

end HodgeAtoms
