module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.coefficient_isos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.quasicoherent
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

/-- The projection to the intermediate thickening realizes the prescribed
quotient on coefficients when the two kernels agree on global functions. -/
theorem affineObstruction_quotient_comparison {U V Q : Scheme.{u}}
    [IsAffine U] [IsAffine V] {i : U ⟶ V} {j : U ⟶ Q} {k : Q ⟶ V}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (hk : IsSquareZeroThickening k) (h : j ≫ k = i)
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (ej : RingHom.ker j.appTop.hom ≃ (comparisonIdeal j).val.obj (op (I(U))))
    (hz : ej 0 = 0)
    (a : comparisonIdeal i ⟶ comparisonIdeal j)
    (ha : ∀ x, a.val.app (op (I(U))) (ei x) =
      ej ⟨k.appTop x.val, appTop_ker_map ((Category.id_comp i).trans h.symm) x⟩)
    {N : SheafOfModules.{u + 1} (O(U))} (hN : N.IsQuasicoherent)
    (g : comparisonIdeal i ⟶ N) (hg : Function.Surjective (g.val.app (op (I(U)))))
    (he : ∀ x : RingHom.ker i.appTop.hom, k.appTop x.val = 0 ↔ g.val.app (op (I(U))) (ei x) = 0) :
    ∃ e : comparisonIdeal j ≅ N, a ≫ e.hom = g := by
  have : IsClosedImmersion k := hk.1
  refine affineObstruction_quotient_iso (comparisonIdeal_isQuasicoherent_of_affine i hi)
    (comparisonIdeal_isQuasicoherent_of_affine j hj) hN a g ?_ hg ?_
  · intro z
    obtain ⟨y, rfl⟩ := ej.surjective z
    obtain ⟨x, hx⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine k).2 y.val
    have hx' : x ∈ RingHom.ker i.appTop.hom := by
      rw [RingHom.mem_ker, ← h, Scheme.Hom.comp_appTop]
      change j.appTop (k.appTop x) = 0
      rw [hx]
      exact y.property
    exact ⟨ei ⟨x, hx'⟩, (ha _).trans (congrArg ej (Subtype.ext hx))⟩
  · intro z
    obtain ⟨x, rfl⟩ := ei.surjective z
    rw [ha, ← he, ← hz, ej.injective.eq_iff]
    exact ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩

/-- The retraction pushout realizes the inclusion of the coefficient kernel
by its universal property on global functions. -/
theorem affineObstruction_inclusion_comparison {U V W : Scheme.{u}}
    [IsAffine U] {i : U ⟶ V} {l : U ⟶ W} {b : V ⟶ W}
    (hl : IsSquareZeroThickening l) (h : i ≫ b = l)
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (el : RingHom.ker l.appTop.hom ≃ (comparisonIdeal l).val.obj (op (I(U))))
    (a : comparisonIdeal l ⟶ comparisonIdeal i)
    (ha : ∀ x, a.val.app (op (I(U))) (el x) =
      ei ⟨b.appTop x.val, appTop_ker_map ((Category.id_comp l).trans h.symm) x⟩)
    {N : SheafOfModules.{u + 1} (O(U))} (hN : N.IsQuasicoherent)
    (f : N ⟶ comparisonIdeal i) (hf : Function.Injective (f.val.app (op (I(U)))))
    {Q : Scheme.{u}} (k : Q ⟶ V)
    (he : ∀ x : RingHom.ker i.appTop.hom, k.appTop x.val = 0 ↔ ∃ y, f.val.app (op (I(U))) y = ei x)
    (hp : ∀ x, k.appTop x = 0 ↔ ∃! y : RingHom.ker l.appTop.hom, b.appTop y.val = x)
    (hb : ∀ y : RingHom.ker l.appTop.hom, k.appTop (b.appTop y.val) = 0) :
    ∃ e : comparisonIdeal l ≅ N, e.hom ≫ f = a := by
  refine affineObstruction_subobject_iso (comparisonIdeal_isQuasicoherent_of_affine l hl)
    hN a f ?_ hf ?_
  · intro u v huv
    obtain ⟨x, rfl⟩ := el.surjective u
    obtain ⟨y, rfl⟩ := el.surjective v
    rw [ha, ha, ei.injective.eq_iff] at huv
    exact congrArg el (((hp _).mp (hb y)).unique (congrArg Subtype.val huv) rfl)
  · intro z
    obtain ⟨x, rfl⟩ := ei.surjective z
    rw [← he]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨y, rfl⟩ := el.surjective u
      rw [ha, ei.injective.eq_iff] at hu
      rw [← hu]
      exact hb y
    · intro hx
      obtain ⟨y, hy, _⟩ := (hp x.val).mp hx
      exact ⟨el y, (ha y).trans (congrArg ei (Subtype.ext hy))⟩

end HodgeAtoms.Stack
