module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.cech_zero_lift_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.derived_cech_class_eq_delta_of_cech_lift

public section
open CategoryTheory Limits Opposite HodgeAtoms.PseudoTorsor
namespace HodgeAtoms.Stack

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasFiniteProducts (WithTerminal C)]
  [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]

/-- A family of local lifts of a global section computes the torsor class
when the difference of their restrictions agrees with the torsor action. -/
theorem derivedCechClass_eq_delta_of_chart_values
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v w})} (hS : S.ShortExact)
    {ι : Type (max u v w)} (U : ι → C) (hU : J.CoversTop U)
    (P : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf J).obj S.X₁))
    (s : ∀ i, P.sheaf.obj.obj (op (U i)))
    (R : InjectiveResolution S.X₃)
    (y : ∀ i, S.X₂.obj.obj (op (U i)))
    (q : Sheaf.H S.X₃ 0)
    (hy : ∀ i, S.g.hom.app (op (U i)) (y i) =
      S.X₃.ΓRes (op (U i)) (hZeroEquivGamma S.X₃ q))
    (hd : ∀ (i j : ι) (V : C) (m : V ⟶ U i) (n : V ⟶ U j)
      (a : S.X₁.obj.obj (op V)),
      abelianSheafToGrpSheafObjEquiv S.X₁ (op V) (.ofAdd a) •
        P.sheaf.obj.map n.op (s j) = P.sheaf.obj.map m.op (s i) →
      S.f.hom.app (op V) a = S.X₂.obj.map n.op (y j) - S.X₂.obj.map m.op (y i)) :
    P.derivedCechClass U hU s = Sheaf.H.δ hS 0 1 rfl q := by
  obtain ⟨t, ht, hdif⟩ := cech_zero_lift_values S.X₂ U y
  refine (derivedCechClass_eq_delta_of_cech_lift hS U hU P s R t ?_
    (hZeroEquivGamma S.X₃ q) ?_).trans ?_
  · apply hdif
    intro b V f m n hm hn
    refine (map_cochain_chart_value S.f U 1 b f _).trans ?_
    apply hd
    exact (P.difference_on_chart_iff U s b f m n hm hn _).mp rfl
  · intro i
    let r := Pi.lift (fun _ : Fin 1 => 𝟙 (WithTerminal.incl.obj (U i)))
    exact (hy i).symm.trans ((congrArg (S.g.hom.app (op (U i))) (ht i).symm).trans
      (map_cochain_chart_value S.g U 0 (fun _ => i) r t).symm)

  · rw [AddEquiv.symm_apply_apply]

end HodgeAtoms.Stack
