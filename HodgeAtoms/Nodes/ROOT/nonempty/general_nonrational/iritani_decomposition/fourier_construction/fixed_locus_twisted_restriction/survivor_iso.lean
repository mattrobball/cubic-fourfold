module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dense_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_lift_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- An affine test cover detects isomorphisms of the big-site bundles. -/
theorem bigJFixed_survivor_dense {D : StackInGroupoids.{0}}
    {A B : StackFiniteLocallyFreeModule D} (φ : B.carrier ⟶ A.carrier)
    (h : ∀ (R : CommRingCat.{0}) (x : St[D].obj ⟨op (Spec R)⟩),
      Function.Bijective (φ.val.app (op ⟨Spec R,x⟩)).hom) :
    Nonempty (B.carrier ≅ A.carrier) := by
  let P := Σ R : CommRingCat.{0}, St[D].obj ⟨op (Spec R)⟩
  let p : P → St[D].CoGrothendieck := fun a => ⟨Spec a.1,a.2⟩
  refine bigJFixed_dense_iso p ?_ B.carrier A.carrier
    (fun a => (LinearEquiv.ofBijective _ (h a.1 a.2)).toModuleIso)
    (fun f m => PresheafOfModules.naturality_apply φ.val f.op m)
  refine ⟨fun z => ?_⟩
  refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  let U := z.base.affineCover
  let g (k : U.I₀) := (U.X k).isoSpec.inv ≫ U.f k
  have hcov : Presieve.ofArrows (fun k => Spec Γ(U.X k, ⊤)) g ∈ Scheme.fppfPrecoverage z.base := by
    refine (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨?_, fun k => ?_⟩
    · intro s
      obtain ⟨k,y,hy⟩ := U.exists_eq s
      exact ⟨k,(U.X k).isoSpec.hom y,by simp [g, ← Scheme.Hom.comp_apply, hy]⟩
    · dsimp [g]
      exact ⟨inferInstance, inferInstance⟩
  refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hcov)
  refine (Sieve.generate_le_iff (X := z.base) (Presieve.ofArrows (fun k => Spec Γ(U.X k, ⊤)) g) _).mpr ?_
  rintro _ _ ⟨k⟩
  let y : P := ⟨_, (St[D].map (g k).op.toLoc).toFunctor.obj z.fiber⟩
  let m : p y ⟶ z := ⟨g k,𝟙 _⟩
  exact ⟨_, m, 𝟙 _, Presieve.in_coverByImage (inducedFunctor p)
    (Y := (y : InducedCategory _ p)) m, (Category.id_comp _).symm⟩

/-- A monic family map carrying one marked section to another identifies their cotangent lines. -/
theorem bigJFixed_survivor_iso {D : StackInGroupoids.{0}} {n k : ℕ}
    {i : Fin n} {j : Fin k}
    {X : St[D] ⟶ markedCurveStack n} {Z : St[D] ⟶ markedCurveStack k}
    (c : MarkedFamilyContraction (X := D) i j X Z)
    (hc : ∀ {R : CommRingCat.{0}} (x : St[D].obj ⟨op (Spec R)⟩), Mono (c.map x))
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} k)}
    {hS' : (markedCurveStack.{0} k).IsStack Scheme.fppfTopology}
    {L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩}
    {M : StackFiniteLocallyFreeModule ⟨markedCurveStack k,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (hM : IsPrestableMarkedCotangentRepresentation j hG' hS' M) :
    Nonempty ((stackFiniteLocallyFree_pullback (Z := D) Z M).carrier ≅
      (stackFiniteLocallyFree_pullback (Z := D) X L).carrier) := by
  let A := stackFiniteLocallyFree_pullback (Z := D) X L
  let B := stackFiniteLocallyFree_pullback (Z := D) Z M
  have hA : IsMarkedCotangentRepresentationAlong i X A :=
    isMarkedCotangentRepresentationAlong_pullback i hG hS X hL
  have hB : IsMarkedCotangentRepresentationAlong j Z B :=
    isMarkedCotangentRepresentationAlong_pullback j hG' hS' Z hM
  obtain ⟨φ,hφ⟩ := bigJFixed_marked_lift_mono i j X Z c hA hB hc
  refine bigJFixed_survivor_dense φ ?_
  intro R x
  let w := CoGrothendieck.mk (F := St[D]) (Spec R) x
  let F := ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom
  let f := F.map (φ.val.app (op w))
  have hl : Module.Invertible R (F.obj (A.carrier.val.obj (op w))) :=
    bigJFixed_line_invertible i hG hS L hL R ((X.app ⟨op (Spec R)⟩).toFunctor.obj x)
  have hm : Module.Invertible R (F.obj (B.carrier.val.obj (op w))) :=
    bigJFixed_line_invertible j hG' hS' M hM R ((Z.app ⟨op (Spec R)⟩).toFunctor.obj x)
  exact Module.Invertible.bijective_of_surjective (f := f.hom) (hφ R x)

end HodgeAtoms.Stack
