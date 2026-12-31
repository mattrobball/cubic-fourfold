module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_weight

public section

open CategoryTheory

namespace HodgeAtoms.Stack


/-- If two operators agree after applying an additive functor, the
comparison on their generalized summands becomes an isomorphism there. -/
theorem bigJFixed_spectral_compare {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {A X Y : C} {a b : A ⟶ A} (h : F.map a = F.map b) (n : ℕ)
    (P : Retract X A) (Q : Retract Y A)
    (hp : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] a) P)
    (hq : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] b) Q) :
    IsIso (F.map (P.i ≫ Q.r)) := by
  have eq : F.map ((fun v : A ⟶ A => v ≫ v)^[n] a) =
      F.map ((fun v : A ⟶ A => v ≫ v)^[n] b) := by
    clear hp hq
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        Functor.map_comp,Functor.map_comp,ih]
  obtain ⟨e,he⟩ := bigJFixed_spectral_iso (bigJFixed_spectral_map F _ P hp)
    (bigJFixed_spectral_map F _ Q hq) (Iso.refl _) (by rw [Iso.refl_hom,Category.comp_id,Category.id_comp,eq])
  have hh : F.map (P.i ≫ Q.r) = e.hom := by
    rw [Iso.refl_hom,Category.comp_id] at he
    rw [Functor.map_comp,← Retract.map_i,← Retract.map_r,← he,Category.assoc,Retract.retract,Category.comp_id]
  rw [hh]
  infer_instance

end HodgeAtoms.Stack
