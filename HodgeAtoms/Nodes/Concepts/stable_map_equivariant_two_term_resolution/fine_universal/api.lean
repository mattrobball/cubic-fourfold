module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system_frames
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} {pol : StableMapPolarizationData Y H hH n d hd}
  [(stableMapPolarizationDegreeProperty Y H n d).IsClosedUnderMapObj]
  (D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol)

/-- The universal frame of a fine moduli scheme is read on each pullback by composing the chosen pullback frame with transport along an isomorphism of the two pullback families. -/
theorem frameFineComparison :
    let Q := stableMapPolarizationDegreeProperty Y H n d
    let F := Q.fullsubcategory
    let A := (MarkedLineSystem.ofPolarization pol).directImage.frames
      (isBaseChangeOn_directImage_ofPolarization pol) (ULift.{0} (Fin (3*d+n-1)))
    let u : F.obj ⟨op D.P⟩ := ⟨⟨D.u_univ,D.u_univ_stable⟩,fun K _ _ s => D.u_univ_degree K s⟩
    ∃ φ : A.Fr D.P u, ∀ T (x : F.obj ⟨op T⟩),
      ∃ read : A.Fr T x ≃ (SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{0} (Fin (3*d+n-1))) ≅
            (Scheme.Modules.pushforward x.obj.obj.of.obj.curve.toBase).obj (pol.sheaf T x.obj.obj).obj),
      ∀ p : T ⟶ D.P, ∃ l : D.pullbackObj T p ⟶ (markedMapPull Y.hom n p).obj D.u_univ,
      ∀ f : (F.map p.op.toLoc).toFunctor.obj u ⟶ x,
        read (A.push f (A.pull p φ)) =
          D.pullbackFrame T p ≪≫ markedTransport pol T _ _ (l ≫ f.hom.hom) := by
  intro Q F A u
  refine ⟨D.frame_univ, fun T x => ⟨Equiv.refl _, fun p => ?_⟩⟩
  let w := (markedMapPull Y.hom n p).obj D.u_univ
  let c := MarkedCartesianMap.ofPull p D.u_univ
  obtain ⟨j,hj⟩ := framedModuli_pullbackFrame D T p w c.hom c.square c.marking c.target
  have h : (A.pull p (X := u) D.frame_univ) ≪≫ markedTransport pol T _ _ j =
      D.pullbackFrame T p := by
    refine Iso.ext (Eq.trans ?_ hj)
    refine (Category.assoc _ _ _).trans (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso
      p.left.toRingCatSheafHom (ULift.{0} (Fin (3*d+n-1)))).inv ≫ k) ?_)
    exact Category.assoc _ _ _
  refine ⟨Groupoid.inv j, fun f => ?_⟩
  have eq : A.pull p (X := u) D.frame_univ ≪≫ markedTransport pol T _ _ f.hom.hom =
      D.pullbackFrame T p ≪≫ markedTransport pol T _ _ (Groupoid.inv j ≫ f.hom.hom) := by
    rw [← h, Iso.trans_assoc, ← markedTransport_comp, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  refine Eq.trans ?_ eq
  have hc := markedMapHom_cartesian f.hom.hom
  apply Iso.ext
  rw [Iso.trans_hom, markedTransport_hom pol _ _ _ _ hc.1 hc.2.1 hc.2.2.1]
  rfl

/-- The universal family of the fine framed scheme represents the first frames on the numerical-degree substack, and arrows preserving a given frame are unique. -/
theorem frameFineUniversal :
    let Q := stableMapPolarizationDegreeProperty Y H n d
    let F := Q.fullsubcategory
    let A := (MarkedLineSystem.ofPolarization pol).directImage.frames
      (isBaseChangeOn_directImage_ofPolarization pol) (ULift.{0} (Fin (3*d+n-1)))
    let u : F.obj ⟨op D.P⟩ := ⟨⟨D.u_univ,D.u_univ_stable⟩,fun K _ _ s => D.u_univ_degree K s⟩
    ∃ φ : A.Fr D.P u,
      (∀ T x (v : A.Fr T x), ∃! p : T ⟶ D.P,
        ∃ f : (F.map p.op.toLoc).toFunctor.obj u ⟶ x, A.push f (A.pull p φ) = v) ∧
      ∀ T x (p : T ⟶ D.P) (f g : (F.map p.op.toLoc).toFunctor.obj u ⟶ x),
        A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g := by
  intro Q F A u
  obtain ⟨φ,hφ⟩ := frameFineComparison D
  refine ⟨φ,?_,?_⟩
  · intro T x v
    obtain ⟨read,hr⟩ := hφ T x
    obtain ⟨p,⟨j,hj⟩,hp⟩ := framedModuli_existsUnique D T x.obj.obj x.obj.property
      (fun K _ _ s => x.property K s) (read v)
    obtain ⟨l,hl⟩ := hr p
    let li := Groupoid.inv l
    refine ⟨p,⟨⟨⟨li ≫ j⟩⟩,read.injective ?_⟩,?_⟩
    · rw [hl]
      change D.pullbackFrame T p ≪≫ markedTransport pol T _ _ (l ≫ Groupoid.inv l ≫ j) = _
      rwa [← Category.assoc, Groupoid.comp_inv, Category.id_comp]
    · rintro q ⟨f,hf⟩
      obtain ⟨m,hm⟩ := hr q
      exact hp q ⟨m ≫ f.hom.hom,(hm f).symm.trans (congrArg read hf)⟩
  · intro T x p f g h
    obtain ⟨read,hr⟩ := hφ T x
    obtain ⟨l,hl⟩ := hr p
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply (cancel_epi l).mp
    exact framedModuli_hom_ext D T x.obj.obj x.obj.property (fun K _ _ s => x.property K s)
      p _ _ ((hl f).symm.trans ((congrArg read h).trans (hl g)))

end HodgeAtoms
