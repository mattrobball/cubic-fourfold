module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# A section over an open is a fraction on an integral affine open

Step of `chartRationalPullback_regularRepresentative`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `Ω` be an affine open of a scheme `U` that is an integral scheme, `u ∈ Ω`, `O` an open of
`U` and `f` a section of `O_U` over `O`. Then there are sections `a, b` over `Ω` with `b ≠ 0`,
its germ `b_u ≠ 0`, and `a = b * f` on `Ω ∩ O`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_fraction"]
theorem chartRegularRep_fraction {U : Scheme.{u}} (Ω O : U.Opens) (_hΩaff : IsAffineOpen Ω)
    (_hΩint : IsIntegral Ω.toScheme) (u : U) (hu : u ∈ Ω) (f : Γ(U, O)) :
    ∃ a b : Γ(U, Ω), b ≠ 0 ∧ U.presheaf.germ Ω u hu b ≠ 0 ∧
      U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op a =
        U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op b *
          U.presheaf.map (homOfLE inf_le_right : Ω ⊓ O ⟶ O).op f := by
  classical
  let V := Ω.toScheme
  let W : V.Opens := Ω.ι ⁻¹ᵁ O
  have hWimage : Ω.ι ''ᵁ W = Ω ⊓ O := by
    ext x
    constructor
    · rintro ⟨y, hyO, rfl⟩
      exact ⟨y.property, hyO⟩
    · rintro ⟨hxΩ, hxO⟩
      exact ⟨⟨x, hxΩ⟩, hxO, rfl⟩
  let fW : Γ(V, W) := by
    rw [Scheme.Opens.toScheme_presheaf_obj]
    exact U.presheaf.map (eqToHom hWimage).op
      (U.presheaf.map (homOfLE inf_le_right).op f)
  by_cases hW : Nonempty W
  · letI : IsIntegral V := _hΩint
    letI : IsAffine V := _hΩaff
    letI : Nonempty (⊤ : V.Opens) := by
      obtain ⟨x, hx⟩ := hW
      exact ⟨⟨x, by trivial⟩⟩
    letI : IsFractionRing Γ(V, ⊤) V.functionField :=
      functionField_isFractionRing_of_isAffineOpen V ⊤ (isAffineOpen_top V)
    let g : V.functionField := V.germToFunctionField W fW
    obtain ⟨aV, bV, hbV, hfrac⟩ := IsFractionRing.div_surjective (Γ(V, ⊤)) g
    let a : Γ(U, Ω) := Ω.topIso.hom aV
    let b : Γ(U, Ω) := Ω.topIso.hom bV
    have hb : b ≠ 0 := by
      have hinj : Function.Injective (fun x : Γ(V, ⊤) => Ω.topIso.hom x) :=
        (ConcreteCategory.isIso_iff_bijective Ω.topIso.hom).mp inferInstance |>.1
      intro hz
      apply (mem_nonZeroDivisors_iff_ne_zero.mp hbV)
      exact hinj (by simpa [b] using hz)
    have hlocal : V.presheaf.germ ⊤ ⟨u, hu⟩ (by trivial) bV ≠ 0 := by
      intro hz
      apply (mem_nonZeroDivisors_iff_ne_zero.mp hbV)
      exact (germ_injective_of_isIntegral V ⟨u, hu⟩ (by trivial)) (by
        simpa only [map_zero] using hz)
    have hrel : U.presheaf.germ Ω u hu b =
        (AlgebraicGeometry.Scheme.Opens.stalkIso Ω (⟨u, hu⟩ : Ω)).hom
          (V.presheaf.germ ⊤ ⟨u, hu⟩ (by trivial) bV) := by
      simp only [b, Scheme.Opens.topIso_hom]
      change U.presheaf.germ Ω u hu
        (U.presheaf.map (eqToHom Ω.ι_image_top.symm).op
          (show Γ(U, Ω.ι ''ᵁ (⊤ : V.Opens)) from bV)) = _
      rw [U.presheaf.germ_res_apply (eqToHom Ω.ι_image_top.symm) u hu]
      rw [← ConcreteCategory.comp_apply,
        ← AlgebraicGeometry.Scheme.Opens.germ_stalkIso_hom (X := U) Ω (V := ⊤)
          (⟨u, hu⟩ : Ω) (by trivial)]
      rfl
    have hbu : U.presheaf.germ Ω u hu b ≠ 0 := by
      intro hz
      apply hlocal
      have hinj : Function.Injective
          ((AlgebraicGeometry.Scheme.Opens.stalkIso Ω (⟨u, hu⟩ : Ω)).hom) :=
        (ConcreteCategory.isIso_iff_bijective
          (AlgebraicGeometry.Scheme.Opens.stalkIso Ω (⟨u, hu⟩ : Ω)).hom).mp inferInstance |>.1
      exact hinj (by simpa [hrel] using hz)
    letI : Nonempty W := hW
    have hη : genericPoint V ∈ W :=
      ((genericPoint_spec V).mem_open_set_iff W.isOpen).mpr (by simpa using hW)
    have hObjTop : Γ(V, ⊤) = Γ(U, Ω.ι ''ᵁ (⊤ : V.Opens)) := rfl
    let aImg : Γ(U, Ω.ι ''ᵁ (⊤ : V.Opens)) := hObjTop ▸ aV
    let bImg : Γ(U, Ω.ι ''ᵁ (⊤ : V.Opens)) := hObjTop ▸ bV
    have hcross : algebraMap (Γ(V, ⊤)) V.functionField bV * g =
        algebraMap (Γ(V, ⊤)) V.functionField aV := by
      exact (mul_comm _ _).trans
        ((div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbV)).mp hfrac).symm
    have hsections : V.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op aV =
        V.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op bV * fW := by
      apply V.germToFunctionField_injective W
      simp only [map_mul]
      rw [V.presheaf.germ_res_apply (homOfLE (show W ≤ ⊤ from le_top))
        (genericPoint V) hη]
      rw [V.presheaf.germ_res_apply (homOfLE (show W ≤ ⊤ from le_top))
        (genericPoint V) hη]
      change V.germToFunctionField ⊤ aV = V.germToFunctionField ⊤ bV * g
      exact hcross.symm
    have hres (z : Γ(V, ⊤)) :
        U.presheaf.map (Ω.ι.opensFunctor.map (homOfLE (show W ≤ ⊤ from le_top))).op z =
          U.presheaf.map (eqToHom hWimage).op
            (U.presheaf.map (homOfLE inf_le_left).op (Ω.topIso.hom z)) := by
      let zImg : Γ(U, Ω.ι ''ᵁ (⊤ : V.Opens)) :=
        hObjTop ▸ z
      have htopEval : Ω.topIso.hom z =
          U.presheaf.map (eqToHom Ω.ι_image_top.symm).op zImg := by
        simp only [Scheme.Opens.topIso_hom]
        rfl
      have hmor : Ω.ι.opensFunctor.map
          (homOfLE (show W ≤ ⊤ from le_top)) =
            eqToHom hWimage ≫ homOfLE inf_le_left ≫ eqToHom Ω.ι_image_top.symm :=
        Subsingleton.elim _ _
      have hmap := congrArg (fun i => U.presheaf.map i.op) hmor
      have hmap2 : U.presheaf.map (Ω.ι.opensFunctor.map
          (homOfLE (show W ≤ ⊤ from le_top))).op =
          U.presheaf.map (eqToHom Ω.ι_image_top.symm).op ≫
            U.presheaf.map (homOfLE inf_le_left).op ≫
              U.presheaf.map (eqToHom hWimage).op := by
        calc
          _ = U.presheaf.map
              (eqToHom hWimage ≫ homOfLE inf_le_left ≫ eqToHom Ω.ι_image_top.symm).op := hmap
          _ = _ := by
            simp only [op_comp, ← Functor.map_comp]
            congr 1
      have htrans := congrArg (fun k => k zImg) hmap2
      simp only [ConcreteCategory.comp_apply] at htrans
      rw [← htopEval] at htrans
      exact htrans
    have hObjW : Γ(V, W) = Γ(U, Ω.ι ''ᵁ W) := rfl
    let fWU : Γ(U, Ω.ι ''ᵁ W) := hObjW ▸ fW
    have hsectionsU :
        U.presheaf.map (Ω.ι.opensFunctor.map (homOfLE (show W ≤ ⊤ from le_top))).op aImg =
          U.presheaf.map (Ω.ι.opensFunctor.map (homOfLE (show W ≤ ⊤ from le_top))).op bImg * fWU := by
      have hc := congrArg (fun t : Γ(V, W) => hObjW ▸ t) hsections
      exact hc
    have hfW : U.presheaf.map (eqToHom hWimage).op
        (U.presheaf.map (homOfLE inf_le_right).op f) = fWU := rfl
    have hab : U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op a =
        U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op b *
          U.presheaf.map (homOfLE inf_le_right : Ω ⊓ O ⟶ O).op f := by
      have hinj : Function.Injective (U.presheaf.map (eqToHom hWimage).op) :=
        (ConcreteCategory.isIso_iff_bijective (U.presheaf.map (eqToHom hWimage).op)).mp
          inferInstance |>.1
      apply hinj
      rw [map_mul, ← hres aV, ← hres bV, hfW]
      exact hsectionsU
    exact ⟨a, b, hb, hbu, hab⟩
  · have hΩO : Ω ⊓ O = ⊥ := by
      apply le_antisymm
      · intro x hx
        apply hW
        exact ⟨⟨x, hx.1⟩, by change Ω.ι ⟨x, hx.1⟩ ∈ O; simpa using hx.2⟩
      · exact bot_le
    refine ⟨0, 1, one_ne_zero, ?_, ?_⟩
    · simpa using (one_ne_zero : (1 : U.presheaf.stalk u) ≠ 0)
    · haveI : Subsingleton Γ(U, Ω ⊓ O) := by
        rw [hΩO]
        infer_instance
      exact Subsingleton.elim _ _

end HodgeAtoms.Stack.IntegralSubstack
