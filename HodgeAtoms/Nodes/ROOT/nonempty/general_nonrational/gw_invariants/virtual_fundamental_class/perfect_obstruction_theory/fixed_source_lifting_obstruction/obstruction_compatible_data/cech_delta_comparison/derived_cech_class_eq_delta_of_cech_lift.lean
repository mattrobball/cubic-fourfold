module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.site_cech_comparison_resolution_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.derived_cech_class_eq_delta_of_cech_lift_of_injective_middle
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Category.Grp.Basic

public section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms.PseudoTorsor

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasFiniteProducts (WithTerminal C)]
  [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w})]

/-- The comparison of signs, part D (first half), step (iii): for a short exact sequence
of abelian sheaves `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, a pseudo-torsor `P` under `S.X₁`, a cover `U`,
and local sections `s_i` of `P`, let `t` be a Čech zero-cochain on the enlarged cover with
values in `S.X₂` whose differential is the image under `S.f` of the section-difference
cocycle, and let `qΓ` be a global section of `S.X₃` whose restrictions are the local values of
the image of `t` under `S.g`. Then the derived Čech class of the sections equals the image
under the connecting homomorphism of `S` of `qΓ` viewed as an element of `H⁰(S.X₃)`: the sign
is `+1`, with no correction. -/
theorem derivedCechClass_eq_delta_of_cech_lift
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v w})} (hS : S.ShortExact)
    {ι : Type (max u v w)} (U : ι → C) (hU : J.CoversTop U)
    (P : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf J).obj S.X₁))
    (s : ∀ i, P.sheaf.obj.obj (op (U i)))
    (R : InjectiveResolution S.X₃)
    (t : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₂)).X 0)
    (ht : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₂)).d 0 1 t =
      ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).map
          (HodgeAtoms.siteCechPresheaf.map S.f)).f 1
        ((P.withTerminal S.X₁).sectionDifferenceCechCochain
          (WithTerminal.incl.obj ∘ U) s))
    (qΓ : (Sheaf.Γ J AddCommGrpCat.{max u v w}).obj S.X₃)
    (hqΓ : ∀ i, S.X₃.ΓRes (op (U i)) qΓ =
      (HodgeAtoms.siteCechPresheaf.obj S.X₃).map
        (Pi.lift (fun _ : Fin 1 => 𝟙 (WithTerminal.incl.obj (U i)))).op
        (Pi.π (fun b : Fin 1 → ι =>
          (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 =>
            WithTerminal.incl.obj (U (b j))))) (fun _ => i)
          (((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).map
            (HodgeAtoms.siteCechPresheaf.map S.g)).f 0 t))) :
    P.derivedCechClass U hU s =
      Sheaf.H.δ hS 0 1 rfl ((hZeroEquivGamma S.X₃).symm qΓ) := by
  classical
  -- embed `S.X₂` into an injective object
  let pres : InjectivePresentation S.X₂ :=
    Classical.choice (EnoughInjectives.presentation S.X₂)
  let E : Sheaf J AddCommGrpCat.{max u v w} := pres.J
  let j : S.X₂ ⟶ E := pres.f
  haveI hE : Injective E := pres.injective
  haveI hj : Mono j := pres.mono
  let Q : Sheaf J AddCommGrpCat.{max u v w} := cokernel (S.f ≫ j)
  let gQ : E ⟶ Q := cokernel.π (S.f ≫ j)
  let S' : ShortComplex (Sheaf J AddCommGrpCat.{max u v w}) :=
    ShortComplex.mk (S.f ≫ j) gQ (cokernel.condition (S.f ≫ j))
  haveI hSf : Mono S.f := hS.mono_f
  haveI hSg : Epi S.g := hS.epi_g
  have hS' : S'.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact ShortComplex.exact_cokernel (S.f ≫ j)
    · dsimp only [S']
      infer_instance
    · dsimp only [S']
      infer_instance
  -- the induced map on the third terms
  have hdesc := CategoryTheory.Limits.CokernelCofork.IsColimit.desc' hS.gIsCokernel
    (j ≫ gQ) (by
      rw [← Category.assoc]
      exact cokernel.condition (S.f ≫ j))
  let τ₃ : S.X₃ ⟶ Q := hdesc.1
  have hτ₃ : S.g ≫ τ₃ = j ≫ gQ := hdesc.2
  let φ : S ⟶ S' := ShortComplex.homMk (𝟙 S.X₁) j τ₃
    (by dsimp only [S']; rw [Category.id_comp])
    (by dsimp only [S']; rw [hτ₃])
  let U' := WithTerminal.incl.obj ∘ U
  let ext := HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
  let D := ext ⋙ cechComplexFunctor U'
  -- transport `t` and `qΓ` to `S'`
  let t' : ((cechComplexFunctor U').obj
      (HodgeAtoms.siteCechPresheaf.obj S'.X₂)).X 0 :=
    (D.map j).f 0 t
  have ht' : ((cechComplexFunctor U').obj
        (HodgeAtoms.siteCechPresheaf.obj S'.X₂)).d 0 1 t' =
      ((cechComplexFunctor U').map
          (HodgeAtoms.siteCechPresheaf.map S'.f)).f 1
        ((P.withTerminal S.X₁).sectionDifferenceCechCochain U' s) := by
    have hcomm := ConcreteCategory.congr_hom ((D.map j).comm 0 1) t
    calc
      ((cechComplexFunctor U').obj
          (HodgeAtoms.siteCechPresheaf.obj S'.X₂)).d 0 1 t'
          = (D.map j).f 1 ((D.obj S.X₂).d 0 1 t) := hcomm
      _ = (D.map j).f 1 ((D.map S.f).f 1
            ((P.withTerminal S.X₁).sectionDifferenceCechCochain U' s)) := by
              exact congrArg (fun x => (D.map j).f 1 x) ht
      _ = ((D.map S.f ≫ D.map j).f 1)
            ((P.withTerminal S.X₁).sectionDifferenceCechCochain U' s) := by
              rw [HomologicalComplex.comp_f, AddCommGrpCat.comp_apply]
      _ = ((D.map (S.f ≫ j)).f 1)
            ((P.withTerminal S.X₁).sectionDifferenceCechCochain U' s) := by
              exact congrArg (fun φ : D.obj S.X₁ ⟶ D.obj E =>
                (φ.f 1) ((P.withTerminal S.X₁).sectionDifferenceCechCochain U' s))
                (Functor.map_comp D S.f j).symm
      _ = ((cechComplexFunctor U').map
              (HodgeAtoms.siteCechPresheaf.map S'.f)).f 1
            ((P.withTerminal S.X₁).sectionDifferenceCechCochain U' s) := by
              rfl
  let qΓ' : (Sheaf.Γ J AddCommGrpCat.{max u v w}).obj S'.X₃ :=
    (Sheaf.Γ J AddCommGrpCat.{max u v w}).map τ₃ qΓ
  let y : ((cechComplexFunctor U').obj
      (HodgeAtoms.siteCechPresheaf.obj S.X₃)).X 0 :=
    (D.map S.g).f 0 t
  let y' : ((cechComplexFunctor U').obj
      (HodgeAtoms.siteCechPresheaf.obj S'.X₃)).X 0 :=
    (D.map S'.g).f 0 t'
  have hy' : y' = (D.map τ₃).f 0 y := by
    dsimp only [y', y, t']
    have hstep1 : (D.map S'.g).f 0 ((D.map j).f 0 t) =
        ((D.map j ≫ D.map S'.g).f 0) t := by
      rw [HomologicalComplex.comp_f, AddCommGrpCat.comp_apply]
    have hstep2 : ((D.map j ≫ D.map S'.g).f 0) t =
        ((D.map (j ≫ S'.g)).f 0) t := by
      exact congrArg (fun φ : D.obj S.X₂ ⟶ D.obj S'.X₃ => (φ.f 0) t)
        (Functor.map_comp D j S'.g).symm
    have hstep3 : ((D.map (j ≫ S'.g)).f 0) t =
        ((D.map (S.g ≫ τ₃)).f 0) t := by
      exact congrArg (fun φ : D.obj S.X₂ ⟶ D.obj S'.X₃ => (φ.f 0) t)
        (congrArg D.map (show j ≫ S'.g = S.g ≫ τ₃ from hτ₃.symm))
    have hstep4 : ((D.map (S.g ≫ τ₃)).f 0) t =
        ((D.map S.g ≫ D.map τ₃).f 0) t := by
      exact congrArg (fun φ : D.obj S.X₂ ⟶ D.obj S'.X₃ => (φ.f 0) t)
        (Functor.map_comp D S.g τ₃)
    have hstep5 : ((D.map S.g ≫ D.map τ₃).f 0) t =
        (D.map τ₃).f 0 ((D.map S.g).f 0 t) := by
      rw [HomologicalComplex.comp_f, AddCommGrpCat.comp_apply]
    exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))
  have hy'_coord (a : Fin 1 → ι) :
      Pi.π (fun b : Fin 1 → ι =>
          (HodgeAtoms.siteCechPresheaf.obj S'.X₃).obj
            (op (∏ᶜ fun j : Fin 1 => U' (b j)))) a y' =
        (ext.map τ₃).app (op (∏ᶜ fun j : Fin 1 => U' (a j)))
          (Pi.π (fun b : Fin 1 → ι =>
            (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj
              (op (∏ᶜ fun j : Fin 1 => U' (b j)))) a y) := by
    have hmap := TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U'
      (ext.obj S.X₃) (ext.map τ₃) 0 a
    have hval := congrArg (fun ψ => ψ y) hmap
    change (ConcreteCategory.hom (Pi.π (fun b : Fin 1 → ι =>
        (HodgeAtoms.siteCechPresheaf.obj S'.X₃).obj
          (op (∏ᶜ fun j : Fin 1 => U' (b j)))) a))
        ((ConcreteCategory.hom ((((cechComplexFunctor U').map (ext.map τ₃)).f 0))) y) =
      (ConcreteCategory.hom ((ext.map τ₃).app
        (op (∏ᶜ fun j : Fin 1 => U' (a j)))))
        ((ConcreteCategory.hom (Pi.π (fun b : Fin 1 → ι =>
          (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj
            (op (∏ᶜ fun j : Fin 1 => U' (b j)))) a)) y) at hval
    calc
      Pi.π (fun b : Fin 1 → ι =>
          (HodgeAtoms.siteCechPresheaf.obj S'.X₃).obj
            (op (∏ᶜ fun j : Fin 1 => U' (b j)))) a y'
          = Pi.π (fun b : Fin 1 → ι =>
              (HodgeAtoms.siteCechPresheaf.obj S'.X₃).obj
                (op (∏ᶜ fun j : Fin 1 => U' (b j)))) a
              ((D.map τ₃).f 0 y) := by rw [hy']
      _ = (ext.map τ₃).app (op (∏ᶜ fun j : Fin 1 => U' (a j)))
            (Pi.π (fun b : Fin 1 → ι =>
              (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj
                (op (∏ᶜ fun j : Fin 1 => U' (b j)))) a y) := hval
  have hqΓ' : ∀ i, S'.X₃.ΓRes (op (U i)) qΓ' =
      (HodgeAtoms.siteCechPresheaf.obj S'.X₃).map
        (Pi.lift (fun _ : Fin 1 => 𝟙 (WithTerminal.incl.obj (U i)))).op
        (Pi.π (fun b : Fin 1 → ι =>
          (HodgeAtoms.siteCechPresheaf.obj S'.X₃).obj (op (∏ᶜ fun j : Fin 1 =>
            WithTerminal.incl.obj (U (b j))))) (fun _ => i) y') := by
    intro i
    have hres : S'.X₃.ΓRes (op (U i)) qΓ' =
        (ext.map τ₃).app (op (U' i)) (S.X₃.ΓRes (op (U i)) qΓ) := by
      have h := congrArg (fun ψ => ψ qΓ) (Sheaf.ΓRes_naturality τ₃ (op (U i)))
      change (ConcreteCategory.hom (S'.X₃.ΓRes (op (U i))))
          ((ConcreteCategory.hom ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map τ₃)) qΓ) =
        (ConcreteCategory.hom (τ₃.hom.app (op (U i))))
          ((ConcreteCategory.hom (S.X₃.ΓRes (op (U i)))) qΓ) at h
      have hR : (ext.map τ₃).app (op (U' i)) = τ₃.hom.app (op (U i)) := rfl
      dsimp only [qΓ']
      rw [hR]
      exact h
    rw [hres, hqΓ i]
    let lift_i : U' i ⟶ ∏ᶜ fun _ : Fin 1 => U' i :=
      Limits.Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))
    have hnat := congrArg (fun ψ => ψ
        (Pi.π (fun b : Fin 1 → ι =>
          (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj
            (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ => i) y))
      ((ext.map τ₃).naturality lift_i.op)
    change (ConcreteCategory.hom ((ext.map τ₃).app (op (U' i))))
        ((ConcreteCategory.hom
          ((HodgeAtoms.siteCechPresheaf.obj S.X₃).map lift_i.op))
          (Pi.π (fun b : Fin 1 → ι =>
            (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj
              (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ => i) y)) =
      (ConcreteCategory.hom
        ((HodgeAtoms.siteCechPresheaf.obj S'.X₃).map lift_i.op))
        ((ConcreteCategory.hom ((ext.map τ₃).app (op (∏ᶜ fun _ : Fin 1 => U' i))))
          (Pi.π (fun b : Fin 1 → ι =>
            (HodgeAtoms.siteCechPresheaf.obj S.X₃).obj
              (op (∏ᶜ fun j : Fin 1 => U' (b j)))) (fun _ => i) y)) at hnat
    exact hnat.trans (congrArg
      (fun z => (HodgeAtoms.siteCechPresheaf.obj S'.X₃).map lift_i.op z)
      (hy'_coord (fun _ : Fin 1 => i)).symm)
  -- apply the injective-middle case to `S'`
  have hmain := derivedCechClass_eq_delta_of_cech_lift_of_injective_middle
    (J := J) (hS := hS') (U := U) (hU := hU) (P := P) (s := s)
    (R := injectiveResolution S'.X₃) (t := t') (ht := ht')
    (qΓ := qΓ') (hqΓ := hqΓ')
  -- naturality of `hZeroEquivGamma` in degree zero
  have hZNat (F G : Sheaf J AddCommGrpCat.{max u v w}) (f : F ⟶ G)
      (x : Sheaf.H F 0) :
      hZeroEquivGamma G (Sheaf.H.map f 0 x) =
        (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f (hZeroEquivGamma F x) := by
    letI : (constantSheaf J AddCommGrpCat.{max u v w}).Additive := by
      change ((Functor.const Cᵒᵖ) ⋙ presheafToSheaf J AddCommGrpCat.{max u v w}).Additive
      infer_instance
    let Z0 : AddCommGrpCat.{max u v w} := AddCommGrpCat.of (ULift.{max u v w} ℤ)
    let A0 : Sheaf J AddCommGrpCat.{max u v w} :=
      (constantSheaf J AddCommGrpCat.{max u v w}).obj Z0
    let ψ : A0 ⟶ F := Abelian.Ext.addEquiv₀ x
    have hx : x = Abelian.Ext.mk₀ ψ := (Abelian.Ext.mk₀_addEquiv₀_apply x).symm
    have hHmap : Sheaf.H.map f 0 x = Abelian.Ext.mk₀ (ψ ≫ f) := by
      rw [hx, Sheaf.H.map_apply]
      simpa using (Abelian.Ext.mk₀_comp_mk₀ ψ f)
    have hhom : (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
        Z0 G (ψ ≫ f) =
        (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv Z0 F ψ ≫
          (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f := by
      change (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv Z0 G (ψ ≫ f) =
        (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv Z0 F ψ ≫
          (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f
      exact (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv_naturality_right
        (X := Z0) (Y := F) (Y' := G) ψ f
    calc
      hZeroEquivGamma G (Sheaf.H.map f 0 x)
          = hZeroEquivGamma G (Abelian.Ext.mk₀ (ψ ≫ f)) := by rw [hHmap]
      _ = (AddCommGrpCat.uliftZMultiplesAddEquiv
            ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj G))
            ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
              Z0 G (ψ ≫ f)) := hZeroEquivGamma_mk₀ G (ψ ≫ f)
      _ = (AddCommGrpCat.uliftZMultiplesAddEquiv
            ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj G))
            ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
              Z0 F ψ ≫ (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f) := by rw [hhom]
      _ = (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f
            ((AddCommGrpCat.uliftZMultiplesAddEquiv
              ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj F))
              ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
                Z0 F ψ)) :=
            AddCommGrpCat.uliftZMultiplesAddEquiv_comp
              (((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
                Z0 F ψ))
              ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map f)
      _ = (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f
            (hZeroEquivGamma F (Abelian.Ext.mk₀ ψ)) := by
                exact (congrArg ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map f)
                  (hZeroEquivGamma_mk₀ F ψ)).symm
      _ = (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f (hZeroEquivGamma F x) := by
                exact congrArg (fun z => (Sheaf.Γ J AddCommGrpCat.{max u v w}).map f
                  (hZeroEquivGamma F z)) hx.symm
  have hx' : (hZeroEquivGamma S'.X₃).symm qΓ' =
      Sheaf.H.map τ₃ 0 ((hZeroEquivGamma S.X₃).symm qΓ) := by
    apply (hZeroEquivGamma S'.X₃).injective
    rw [AddEquiv.apply_symm_apply]
    rw [hZNat S.X₃ S'.X₃ τ₃ ((hZeroEquivGamma S.X₃).symm qΓ)]
    rw [AddEquiv.apply_symm_apply]
  have hδnat := Sheaf.H.δ_naturality (h₁ := hS) (h₂ := hS') (f := φ)
    (n₀ := 0) (n₁ := 1) (h := rfl) ((hZeroEquivGamma S.X₃).symm qΓ)
  calc
    P.derivedCechClass U hU s =
        Sheaf.H.δ hS' 0 1 rfl ((hZeroEquivGamma S'.X₃).symm qΓ') := hmain
    _ = Sheaf.H.δ hS' 0 1 rfl
          (Sheaf.H.map φ.τ₃ 0 ((hZeroEquivGamma S.X₃).symm qΓ)) := by
            rw [hx']
            simp [φ]
    _ = Sheaf.H.map φ.τ₁ 1
          (Sheaf.H.δ hS 0 1 rfl ((hZeroEquivGamma S.X₃).symm qΓ)) := hδnat
    _ = Sheaf.H.δ hS 0 1 rfl ((hZeroEquivGamma S.X₃).symm qΓ) := by
          rw [show φ.τ₁ = 𝟙 S.X₁ from rfl]
          exact Sheaf.H.map_id_apply _

end HodgeAtoms.PseudoTorsor
