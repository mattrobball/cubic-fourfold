module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackLocalGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDerivedInternalHomCoherence
import TauCeti.CategoryTheory.Sites.Grothendieck

public section

open CategoryTheory Opposite Stacks.Sheaves.LocalGeneration

namespace HodgeAtoms

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} {Z H N : SheafOfModules.{w} R}

/-- Equality on a locally spanning tuple determines the restriction of a module map. -/
theorem hom_ext_of_locallySpans [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    {U : C} {n : ℕ} (s : Fin n → H.val.obj (op U))
    (hs : LocallySpans H s) (a b : H ⟶ N)
    (he : ∀ i, a.val.app (op U) (s i) = b.val.app (op U) (s i)) :
    (SheafOfModules.overFunctor R U).map a = (SheafOfModules.overFunctor R U).map b := by
  ext V x
  let Y := V.unop.left
  let g := V.unop.hom
  change a.val.app (op Y) x = b.val.app (op Y) x
  have hN := (isSheaf_iff_isSheaf_of_type J _).1 (moduleUnderlying N).property
  apply (hN _ (hs Y g x)).isSeparatedFor.ext
  intro W f hf
  obtain ⟨c, hc⟩ := hf
  change N.val.map f.op (a.val.app (op Y) x) = N.val.map f.op (b.val.app (op Y) x)
  rw [← PresheafOfModules.naturality_apply a.val f.op x, ← PresheafOfModules.naturality_apply b.val f.op x,
    show H.val.map f.op x = restr H f.op x from rfl, ← hc, combinationValue]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have eg := (PresheafOfModules.naturality_apply a.val g.op (s i)).trans
    ((congrArg (fun t => N.val.map g.op t) (he i)).trans
      (PresheafOfModules.naturality_apply b.val g.op (s i)).symm)
  exact (PresheafOfModules.naturality_apply a.val f.op (H.val.map g.op (s i))).trans
    ((congrArg (fun t => N.val.map f.op t) eg).trans
      (PresheafOfModules.naturality_apply b.val f.op (H.val.map g.op (s i))).symm)

/-- A finite type quotient admits local finite spanning tuples lifted to the source. -/
theorem locallySpanningLifts [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (p : Z ⟶ H) [Epi p] [H.IsFiniteType] (U : C) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (f : V ⟶ U), S f →
      ∃ (n : ℕ) (s : Fin n → Z.val.obj (op V)),
        LocallySpans H (fun i => p.val.app (op V) (s i)) := by
  classical
  let S : Sieve U := {
    arrows := fun V _ => ∃ (n : ℕ) (s : Fin n → Z.val.obj (op V)),
      LocallySpans H (fun i => p.val.app (op V) (s i))
    downward_closed := by
      rintro V W f ⟨n,s,hs⟩ g
      refine ⟨n, fun i => Z.val.map g.op (s i), ?_⟩
      simpa only [PresheafOfModules.naturality_apply, restr] using locallySpans_map hs g }
  refine ⟨S, ?_, fun _ _ h => h⟩
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData H
  apply J.transitive (q.coversTop U)
  intro V f hf
  obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp hf
  let σ := q.generators i
  have : Finite σ.I := (hq.isFiniteType i).finite
  let : Fintype σ.I := Fintype.ofFinite σ.I
  let n := Fintype.card σ.I
  let s : Fin n → H.val.obj (op V) := fun j =>
    H.val.map g.op ((σ.s ((Fintype.equivFin σ.I).symm j)).val (op (Over.mk (𝟙 (q.X i)))))
  have hs : LocallySpans H s := locallySpans_map
    (locallySpans_of_generatingSections_over H σ n (Fintype.equivFin σ.I)) g
  let φ := (PresheafOfModules.toPresheaf R.obj).map p.val
  have : Presheaf.IsLocallySurjective J φ :=
    Stacks.SheafOfModules.locallySurjective_val_of_epi p
  let L : Fin n → Sieve V := fun j => Presheaf.imageSieve φ (U := V) (s j)
  refine J.superset_covering ?_ (J.iInf_mem (S := L) fun j =>
    Presheaf.imageSieve_mem J φ (U := op V) (s j))
  intro W k hk
  have lifts (j : Fin n) : ∃ t : Z.val.obj (op W),
      p.val.app (op W) t = H.val.map k.op (s j) := (iInf_le L j : _ ≤ _) k hk
  choose t ht using lifts
  refine ⟨n,t,?_⟩
  simpa only [ht, restr] using locallySpans_map hs k

end HodgeAtoms
