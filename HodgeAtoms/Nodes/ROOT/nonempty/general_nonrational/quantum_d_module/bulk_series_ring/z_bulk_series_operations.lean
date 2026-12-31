module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
public import TauCeti.Data.Finsupp.MapDomain

@[expose] public section

namespace HodgeAtoms

/-- Include series independent of z, construct coordinate monomials, substitute -z for z,
and compute the sign for moving a homogeneous cohomology class past a coefficient. -/
@[blueprint "z_bulk_series_operations"]
noncomputable def zBulkSeriesOperations
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j) :
    let S := (signedSeriesRingData pieces d ε hEven hParity).1
    let T := (zBulkSeriesRing pieces d ε hEven hParity).1.1
    (S →+ T) × (WithBot J → T) × (T →+ T) × (ZMod 2 → T →+ T) := by
  classical
  let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
  let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hParityZ : ∀ j, (dz j : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let F := signedCoefficientFamily pieces d ε hEven hParity
  let G := signedCoefficientFamily pieces dz εz hEven hParityZ
  let family := F.2.2.2.1
  let zFamily := G.2.2.2.1
  letI : ∀ w, AddCommGroup (family w) := fun _ => Pi.addCommGroup
  letI : ∀ w, AddCommGroup (zFamily w) := fun _ => Pi.addCommGroup
  change ((DirectSum ℤ family) →+ (DirectSum ℤ zFamily)) ×
    (WithBot J → DirectSum ℤ zFamily) × ((DirectSum ℤ zFamily) →+ (DirectSum ℤ zFamily)) ×
    (ZMod 2 → (DirectSum ℤ zFamily) →+ (DirectSum ℤ zFamily))
  let dropZ (K : ↥G.2.2.1) : ↥F.2.2.1 :=
    ⟨K.1.comapDomain (fun j : J => (j : WithBot J)) WithBot.coe_injective.injOn,
      fun j hj => K.2 (j : WithBot J) hj⟩
  have weight_dropZ (K : ↥G.2.2.1) (hK : K.1 ⊥ = 0) :
      Finsupp.weight d (dropZ K).1 = Finsupp.weight dz K.1 := by
    have hs : (↑K.1.support : Set (WithBot J)) ⊆ Set.range (fun j : J => (j : WithBot J)) := by
      intro j hj
      cases j with
      | bot => exact (Finsupp.mem_support_iff.mp hj hK).elim
      | coe j => exact ⟨j, rfl⟩
    have he := Finsupp.mapDomain_comapDomain (fun j : J => (j : WithBot J))
      WithBot.coe_injective K.1 hs
    rw [← he, Finsupp.weight_mapDomain]
    rfl
  let includeCoeff (w : ℤ) (K : ↥G.2.2.1) : family w →+
      ↥(pieces (w - Finsupp.weight dz K.1)) :=
    if hK : K.1 ⊥ = 0 then
      { toFun := fun a => ⟨(a (dropZ K)).1, by
          rw [← weight_dropZ K hK]
          exact (a (dropZ K)).2⟩
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    else 0
  let includeWeight (w : ℤ) : family w →+ zFamily w :=
    { toFun := fun a K => includeCoeff w K a
      map_zero' := by
        funext K
        exact map_zero (includeCoeff w K)
      map_add' := by
        intro a b
        funext K
        exact map_add (includeCoeff w K) a b }
  let coordinate (j : WithBot J) : DirectSum ℤ zFamily :=
    DirectSum.of zFamily (dz j) fun K =>
      if hK : K.1 = Finsupp.single j 1 then
        ⟨1, by
          rw [hK, Finsupp.weight_single, one_smul, sub_self]
          exact SetLike.one_mem_graded pieces⟩
      else 0
  let reflectWeight (w : ℤ) : zFamily w →+ zFamily w :=
    let sign (K : ↥G.2.2.1) : ↥(pieces (w - Finsupp.weight dz K.1)) →+
        ↥(pieces (w - Finsupp.weight dz K.1)) :=
      if Odd (K.1 ⊥) then negAddMonoidHom else AddMonoidHom.id _
    { toFun := fun a K => sign K (a K)
      map_zero' := by
        funext K
        exact map_zero (sign K)
      map_add' := by
        intro a b
        funext K
        exact map_add (sign K) (a K) (b K) }
  let twist (p : ZMod 2) := gradedSign (F := zFamily) (fun w => p = 1 ∧ Odd w)
  exact (DirectSum.map includeWeight, coordinate, DirectSum.map reflectWeight, twist)

end HodgeAtoms
