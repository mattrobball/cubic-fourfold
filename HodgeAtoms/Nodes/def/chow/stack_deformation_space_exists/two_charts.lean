module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the images of `s` under `t` and of `s'` under `t'` are isomorphic, then so are the images of
their composites with a third morphism. -/
private theorem nonempty_two_charts_iso_precomp {T T' : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Z) (t' : StackInGroupoids.Hom (schemeStack T') Z)
    {V L : Scheme.{u}} (a : L ⟶ V) {s : V ⟶ T} {s' : V ⟶ T'}
    (h : Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    Nonempty ((t.app ⟨op L⟩).toFunctor.obj ⟨⟨a ≫ s⟩⟩ ≅
      (t'.app ⟨op L⟩).toFunctor.obj ⟨⟨a ≫ s'⟩⟩) := by
  obtain ⟨e⟩ := h
  let n := Cat.Hom.toNatIso (t.naturality a.op.toLoc)
  let n' := Cat.Hom.toNatIso (t'.naturality a.op.toLoc)
  exact ⟨n.app ⟨⟨s⟩⟩ ≪≫ (Z.toSchPseudofunctor.map a.op.toLoc).toFunctor.mapIso e ≪≫
    (n'.app ⟨⟨s'⟩⟩).symm⟩

/-- One inclusion of `centre_comap_eq_of_two_charts`. -/
private theorem centre_comap_le_of_two_charts {W Z : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z}
    {U T : Scheme.{u}} {i : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) W} {t : StackInGroupoids.Hom (schemeStack T) Z}
    (h : IsTwoCartesian j (schemeStackMap i) w t)
    {U' T' : Scheme.{u}} {i' : U' ⟶ T'} [AlgebraicGeometry.IsClosedImmersion i']
    {j' : StackInGroupoids.Hom (schemeStack U') W} {t' : StackInGroupoids.Hom (schemeStack T') Z}
    (h' : IsTwoCartesian j' (schemeStackMap i') w t') {V : Scheme.{u}} {s : V ⟶ T} {s' : V ⟶ T'}
    (e : Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
      (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    i'.ker.comap s' ≤ i.ker.comap s := by
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback i (IsPullback.of_hasPullback s i),
    ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' (IsPullback.of_hasPullback s' i')]
  obtain ⟨g, hg⟩ : ∃ g : pullback s i ⟶ U', g ≫ i' = pullback.fst s i ≫ s' := by
    obtain ⟨x, ⟨kx⟩⟩ := (chartFactors h (pullback.fst s i ≫ s)).1
      ⟨pullback.snd s i, pullback.condition.symm⟩
    obtain ⟨m⟩ := nonempty_two_charts_iso_precomp t t' (pullback.fst s i) e
    exact (chartFactors h' (pullback.fst s i ≫ s')).2 ⟨x, ⟨kx ≪≫ m⟩⟩
  simpa only [pullback.lift_fst] using
    Scheme.Hom.le_ker_comp (pullback.lift (pullback.fst s i) g hg.symm) (pullback.fst s' i')

/-- Let `t` and `t'` be two charts of `Z`, and let the centre `W` have ideals `I` and `I'` in them.
Two morphisms to the charts whose images in `Z` are isomorphic pull `I` and `I'` back to the same
ideal. -/
theorem centre_comap_eq_of_two_charts {W Z : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z}
    {U T : Scheme.{u}} {i : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) W} {t : StackInGroupoids.Hom (schemeStack T) Z}
    (h : IsTwoCartesian j (schemeStackMap i) w t)
    {U' T' : Scheme.{u}} {i' : U' ⟶ T'} [AlgebraicGeometry.IsClosedImmersion i']
    {j' : StackInGroupoids.Hom (schemeStack U') W} {t' : StackInGroupoids.Hom (schemeStack T') Z}
    (h' : IsTwoCartesian j' (schemeStackMap i') w t') {V : Scheme.{u}} {s : V ⟶ T} {s' : V ⟶ T'}
    (e : Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
      (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    i.ker.comap s = i'.ker.comap s' :=
  le_antisymm (centre_comap_le_of_two_charts h' h (e.map Iso.symm))
    (centre_comap_le_of_two_charts h h' e)

/-- If the composites of `p` with `r` and of `f` with `t` are isomorphic, the same holds for `p'`,
`f'`, `t'`, and `p` takes `s` to an object isomorphic to the image of `s'` under `p'`, then `t` takes
`s ≫ f` to an object isomorphic to the image of `s' ≫ f'` under `t'`. -/
theorem nonempty_iso_of_two_comp_iso {P T P' T' : Scheme.{u}} {L Z : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom L Z)
    (p : StackInGroupoids.Hom (schemeStack P) L) (f : P ⟶ T)
    (t : StackInGroupoids.Hom (schemeStack T) Z)
    (δ : @Iso ((schemeStack P).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p.vcomp r) ((schemeStackMap f).vcomp t))
    (p' : StackInGroupoids.Hom (schemeStack P') L) (f' : P' ⟶ T')
    (t' : StackInGroupoids.Hom (schemeStack T') Z)
    (δ' : @Iso ((schemeStack P').toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p'.vcomp r) ((schemeStackMap f').vcomp t'))
    {V : Scheme.{u}} {s : V ⟶ P} {s' : V ⟶ P'}
    (h : Nonempty ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (p'.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨s ≫ f⟩⟩ ≅
      (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨s' ≫ f'⟩⟩) := by
  obtain ⟨e⟩ := h
  let n := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op V⟩)
  let n' := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ' ⟨op V⟩)
  exact ⟨(n.app ⟨⟨s⟩⟩).symm ≪≫ (r.app ⟨op V⟩).toFunctor.mapIso e ≪≫ n'.app ⟨⟨s'⟩⟩⟩

/-- If the composites of `p` and `p'` with a map to the stack of a scheme are given by `f` and `f'`,
and `p` takes `s` to an object isomorphic to the image of `s'` under `p'`, then
`s ≫ f = s' ≫ f'`. -/
theorem comp_eq_of_two_charts_iso {P P' A : Scheme.{u}} {L : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom L (schemeStack A))
    (p : StackInGroupoids.Hom (schemeStack P) L) (f : P ⟶ A) (hf : p.vcomp r = schemeStackMap f)
    (p' : StackInGroupoids.Hom (schemeStack P') L) (f' : P' ⟶ A)
    (hf' : p'.vcomp r = schemeStackMap f') {V : Scheme.{u}} {s : V ⟶ P} {s' : V ⟶ P'}
    (h : Nonempty ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (p'.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    s ≫ f = s' ≫ f' := by
  obtain ⟨e⟩ := h
  have k : ((p.vcomp r).app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ⟶
      ((p'.vcomp r).app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩ := (r.app ⟨op V⟩).toFunctor.map e.hom
  rw [hf, hf'] at k
  exact Pseudofunctor.ofPresheaf.eq_of_hom k

/-- An isomorphism between the composites of `s` with `p` and of `s'` with `p'` gives an isomorphism
between the images of `s` under `p` and of `s'` under `p'`. -/
theorem nonempty_iso_of_vcomp_iso {V P P' : Scheme.{u}} {L : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (schemeStack P) L) (p' : StackInGroupoids.Hom (schemeStack P') L)
    (s : V ⟶ P) (s' : V ⟶ P')
    (β : @Iso ((schemeStack V).toSchPseudofunctor ⟶ L.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap s).vcomp p)
      ((schemeStackMap s').vcomp p')) :
    Nonempty ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (p'.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩) := by
  let n := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op V⟩)).app ⟨⟨𝟙 V⟩⟩
  have h : (((schemeStackMap s).vcomp p).app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩ =
      (p.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ :=
    congrArg (fun m : V ⟶ P => (p.app ⟨op V⟩).toFunctor.obj ⟨⟨m⟩⟩) (Category.id_comp s)
  have h' : (((schemeStackMap s').vcomp p').app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩ =
      (p'.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩ :=
    congrArg (fun m : V ⟶ P' => (p'.app ⟨op V⟩).toFunctor.obj ⟨⟨m⟩⟩) (Category.id_comp s')
  exact ⟨eqToIso h.symm ≪≫ n ≪≫ eqToIso h'⟩

end HodgeAtoms.Stack
