module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open CategoryTheory Opposite AlgebraicGeometry

/-- A finite locally free sheaf of constant rank `d` admits locally free
generator data whose local index types are all equivalent to `Fin d`. -/
@[blueprint "constant_rank_frame_data"]
theorem constant_rank_frame_data.{u}
    (Y : Scheme.{u})
    [∀ V : Y.Opens, HasWeakSheafify ((Opens.grothendieckTopology Y).over V) AddCommGrpCat]
    [∀ V : Y.Opens, ((Opens.grothendieckTopology Y).over V).WEqualsLocallyBijective AddCommGrpCat]
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y) (d : ℕ)
    (hE : ∀ x : Y, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x = d) :
    ∃ q : SheafOfModules.LocalGeneratorsData.{u} E.obj,
      q.IsLocallyFreeData ∧
      ∀ j : q.I, Nonempty ((q.generators j).I ≃ Fin d) := by
  obtain ⟨q, hq, hq'⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType E.obj).1
      E.property
  have hcov : TopologicalSpace.IsOpenCover q.X :=
    (Opens.coversTop_iff _ _).mp q.coversTop
  let I' := {j : q.I // ∃ x : Y, x ∈ q.X j}
  have hcov' : TopologicalSpace.IsOpenCover (fun j : I' => q.X j.1) := by
    apply TopologicalSpace.IsOpenCover.mk
    apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top,
      Set.iUnion_eq_univ_iff]
    intro x
    obtain ⟨j, hj⟩ := hcov.exists_mem x
    exact ⟨⟨j, ⟨x, hj⟩⟩, hj⟩
  refine ⟨{ I := I'
            X := fun j => q.X j.1
            coversTop := (Opens.coversTop_iff _ _).mpr hcov'
            generators := fun j => q.generators j.1 }, ⟨fun j => hq.isIso j.1⟩, ?_⟩
  rintro ⟨j, x, hx⟩
  have : Finite (q.generators j).I := (hq'.isFiniteType j).finite
  have : IsIso (q.generators j).π := hq.isIso j
  have hcard : Nat.card (q.generators j).I = d := by
    rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard E hx
      (q.generators j)]
    exact hE x
  exact ⟨(Finite.equivFin _).trans (finCongr hcard)⟩
