module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.power_pair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.twist_pair
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.descend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_comm

public section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Keep the target approximation standard by twisting the source of the
coordinate power map instead. The source quotient remains isomorphic to
the standard quotient and its representation has the same dimension. -/
theorem bigJFixed_power_source (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b) (s : ℕ)
    (v d v' d' : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) (hc' : d' - v' < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    letI := a.pair.torsorObject.act
    ∃ (c : EdidinGrahamStablePair (K := ℂ) 1 v' d')
      (i : c.pair.torsorObject.E ⟶ a.pair.torsorObject.E)
      (g : c.pair.quotient ⟶ a.pair.quotient),
      letI := c.pair.torsorObject.act
      c.codim = s + 1 ∧ c.pair.dimension = a.pair.dimension ∧
      Nonempty (c.pair.quotient ≅ a.pair.quotient) ∧
      γ[(T).X, c.pair.torsorObject.E] ≫ i =
        (b.hom.hom ⊗ₘ i) ≫ γ[(T).X, a.pair.torsorObject.E] ∧
      i ≫ a.pair.torsorObject.π = c.pair.torsorObject.π ≫ g ∧
      IsFinite i.left ∧ Surjective i.left := by
  intro a
  letI := a.pair.torsorObject.act
  have tor : IsFppfGTorsor (G := (T).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  obtain ⟨φ, i₀, heq₀, hfin, hsurj⟩ := exists_rankOnePowerSelf b hb s v d hc
  obtain ⟨c, l, q, hcod, hdim, _, hl⟩ := exists_twistedStablePair φ.symm (v' := v') (d' := d') a hc'
  letI := c.pair.torsorObject.act
  have torc : IsFppfGTorsor (G := (T).X) c.pair.torsorObject.π := c.pair.torsorObject.isTorsor
  let i := l.hom ≫ i₀
  have hi : γ[(T).X, c.pair.torsorObject.E] ≫ i =
      (b.hom.hom ⊗ₘ i) ≫ γ[(T).X, a.pair.torsorObject.E] := by
    have hφ : φ.symm.hom.hom.hom ≫ (b ≫ φ.hom).hom.hom = b.hom.hom := by
      change (φ.inv ≫ b ≫ φ.hom).hom.hom = b.hom.hom
      rw [← Category.assoc, bigJFixed_isogeny_comm φ.inv b, Category.assoc,
        φ.inv_hom_id, Category.comp_id]
    dsimp only [i]
    rw [← Category.assoc, hl, Category.assoc, heq₀, ← Category.assoc,
      tensorHom_comp_tensorHom, hφ]
  obtain ⟨g, hg, -⟩ := torsor_map_of_equivariant (πU := c.pair.torsorObject.π)
    (πV := a.pair.torsorObject.π) (p := b.hom.hom) (i := i) hi.symm
  have hli : IsIso l.hom.left := inferInstanceAs (IsIso ((Over.forget _).map l.hom))
  have hil : i.left = l.hom.left ≫ i₀.left := rfl
  refine ⟨c, i, g, hcod, hdim, ⟨q⟩, hi, hg, ?_, ?_⟩
  · rw [hil]; infer_instance
  · rw [hil]; infer_instance

end HodgeAtoms
