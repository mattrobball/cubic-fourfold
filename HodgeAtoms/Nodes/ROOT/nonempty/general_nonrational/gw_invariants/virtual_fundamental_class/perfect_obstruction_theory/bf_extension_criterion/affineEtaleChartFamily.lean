module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A Deligne-Mumford stack has a jointly surjective family of affine étale charts:
the affine opens of an étale atlas scheme, composed with the atlas. Joint surjectivity
means every point of every test scheme mapping to the stack lifts, through some
chart's representing algebraic space, to the given point. -/
theorem exists_jointAffineEtaleCharts {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) :
    ∃ (ι : Type u) (Ui : ι → Scheme.{u})
      (u : ∀ i, StackInGroupoids.Hom (schemeStack (Ui i)) X),
      (∀ i, IsAffine (Ui i)) ∧
      (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (u i)) ∧
      ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
        ∃ i, ∃ sp : SpaceRep (u i) t, ∃ y : Points sp.space,
          Points.map sp.toBase y = schemePoint T x := by
  obtain ⟨U, p, hpEt, hpSurj⟩ := hX.exists_etale_atlas
  have huEt : ∀ i : {V : U.Opens // V ∈ U.affineOpens},
      IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap i.1.ι).vcomp p) := by
    intro i
    rw [HodgeAtoms.schemeStackMap_def]
    exact isRepresentableWith_etale_ofPresheafHom_vcomp i.1.ι p hpEt
  refine ⟨{V : U.Opens // V ∈ U.affineOpens},
    fun i => i.1.toScheme,
    fun i => (HodgeAtoms.schemeStackMap i.1.ι).vcomp p,
    fun i => inferInstance, huEt, ?_⟩
  intro T t x
  obtain ⟨Rp, hRp⟩ := hpSurj.2.2 T t
  obtain ⟨π, hπsurj⟩ := hRp
  let w : π.U ⟶ T := yoneda.preimage (π.a ≫ Rp.toBase)
  have hw : Surjective w := hπsurj
  obtain ⟨w₀, hw₀⟩ := hw.surj x
  let yR : Points Rp.space := Points.map π.a (schemePoint π.U w₀)
  have hyR : Points.map Rp.toBase yR = schemePoint T x := by
    calc Points.map Rp.toBase yR
        = Points.map (π.a ≫ Rp.toBase) (schemePoint π.U w₀) :=
          (pointsMap_comp π.a Rp.toBase _).symm
      _ = Points.map (yoneda.map w) (schemePoint π.U w₀) := by
          rw [yoneda.map_preimage]
      _ = schemePoint T (w w₀) := schemePoint_map w w₀
      _ = schemePoint T x := by rw [hw₀]
  obtain ⟨a₀, ha₀⟩ := Points.exists_rep yR
  have hS := HodgeAtoms.Stack.isSpecOfField_subsingleton a₀.isSpecOfField
  haveI := hS.1
  obtain ⟨s0⟩ := hS.2
  let cRp := (Rp.equiv (op a₀.S)).obj
    (show ULift.{u + 1} (Discrete (Rp.space.obj (op a₀.S))) from ⟨⟨a₀.x⟩⟩)
  let g₀ : a₀.S ⟶ U := pt (yoneda.obj U) cRp.fst
  obtain ⟨_, ⟨V, hVaff, rfl⟩, huV, -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g₀ s0)) isOpen_univ
  have hrange : Set.range (⇑g₀) ⊆ Set.range (⇑(Scheme.Opens.ι V)) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨g₀ s0, huV⟩, ?_⟩
    show g₀ s0 = g₀ s
    exact congrArg g₀ (Subsingleton.elim s0 s)
  let gV : a₀.S ⟶ Scheme.Opens.toScheme V := IsOpenImmersion.lift (Scheme.Opens.ι V) g₀ hrange
  have hgV : gV ≫ Scheme.Opens.ι V = g₀ :=
    IsOpenImmersion.lift_fac (Scheme.Opens.ι V) g₀ hrange
  obtain ⟨Rc, _hRc⟩ := (huEt ⟨V, hVaff⟩).2.2 T t
  refine ⟨⟨V, hVaff⟩, Rc, ?_⟩
  haveI := Rc.isEquivalence (op a₀.S)
  let fstObj : (schemeStack (Scheme.Opens.toScheme V)).toSchPseudofunctor.obj ⟨op a₀.S⟩ :=
    ULift.up (Discrete.mk gV)
  have hfst : ((HodgeAtoms.schemeStackMap (Scheme.Opens.ι V)).app ⟨op a₀.S⟩).toFunctor.obj
        fstObj =
      cRp.fst := by
    apply pt_injective (P := yoneda.obj U)
    show pt (yoneda.obj U)
      (((HodgeAtoms.schemeStackMap (Scheme.Opens.ι V)).app ⟨op a₀.S⟩).toFunctor.obj
      (ULift.up (Discrete.mk gV))) = pt (yoneda.obj U) cRp.fst
    exact hgV
  let catObj : CategoricalPullback
      (((HodgeAtoms.schemeStackMap (Scheme.Opens.ι V)).vcomp p).app ⟨op a₀.S⟩).toFunctor
      (t.app ⟨op a₀.S⟩).toFunctor :=
    ⟨fstObj, cRp.snd,
      eqToIso (congrArg (p.app ⟨op a₀.S⟩).toFunctor.obj hfst) ≪≫ cRp.iso⟩
  refine ⟨Points.mk ⟨a₀.S, a₀.isSpecOfField,
    pt Rc.space ((Rc.equiv (op a₀.S)).objPreimage catObj)⟩, ?_⟩
  have h1 : Rc.toBase.app (op a₀.S)
        (pt Rc.space ((Rc.equiv (op a₀.S)).objPreimage catObj))
      = pt (yoneda.obj T) cRp.snd := by
    have hSnd : pt (yoneda.obj T)
          ((Rc.equiv (op a₀.S)).obj ((Rc.equiv (op a₀.S)).objPreimage catObj)).snd
        = pt (yoneda.obj T) catObj.snd :=
      hom_eq (yoneda.obj T) (((Rc.equiv (op a₀.S)).objObjPreimageIso catObj).hom.snd)
    have hEq1 : Rc.toBase.app (op a₀.S)
          (pt Rc.space ((Rc.equiv (op a₀.S)).objPreimage catObj))
        = pt (yoneda.obj T)
          ((Rc.equiv (op a₀.S)).obj ((Rc.equiv (op a₀.S)).objPreimage catObj)).snd := rfl
    exact hEq1.trans hSnd
  have h2 : Rp.toBase.app (op a₀.S) a₀.x = pt (yoneda.obj T) cRp.snd := rfl
  rw [Points.map_mk, ← hyR, ← ha₀, Points.map_mk, h1, h2]

end HodgeAtoms
