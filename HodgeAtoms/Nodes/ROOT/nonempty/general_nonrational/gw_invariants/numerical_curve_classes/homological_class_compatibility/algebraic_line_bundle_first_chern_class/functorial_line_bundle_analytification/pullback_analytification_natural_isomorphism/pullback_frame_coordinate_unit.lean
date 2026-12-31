module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Let `z : T ⟶ X` and `f : X ⟶ Y` be morphisms of schemes, `M` an `𝒪_Y`-module with a rank-one
frame on the open `V`, and suppose `f ∘ z` maps `T` into `V`. For any rank-one frame of `f^* M` on
an open `V'` of `X`, the coordinate of the pulled-back generator of `M`, on `f⁻¹ V ⊓ V'`, becomes
a unit after pulling back along `z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.pullback_frame_coordinate_unit"]
theorem pullbackFrameCoordinate_isUnit
    {T X Y : Scheme.{u}} (z : T ⟶ X) (f : X ⟶ Y) (M : Y.Modules) {V : Y.Opens}
    (e : SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ M.over V)
    (hV : ∀ t : T, f (z t) ∈ V) {V' : X.Opens}
    (e' : SheafOfModules.free (R := X.ringCatSheaf.over V') PUnit ≅
      ((Scheme.Modules.pullback f).obj M).over V') :
    IsUnit (z.app (f ⁻¹ᵁ V ⊓ V')
      (Scheme.Modules.trivializationCoordinate ((Scheme.Modules.pullback f).obj M) e'
        (infLERight (f ⁻¹ᵁ V) V')
        (((Scheme.Modules.pullback f).obj M).presheaf.map (infLELeft (f ⁻¹ᵁ V) V').op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app V
            (Scheme.Modules.trivializationGenerator M e))))) := by
  let N := (Scheme.Modules.pullback f).obj M
  let K₁ : X.Modules := (Scheme.Modules.pushforward z).obj (SheafOfModules.unit T.ringCatSheaf)
  let K₂ : Y.Modules := (Scheme.Modules.pushforward f).obj K₁
  have hle (A : Y.Opens) : z ⁻¹ᵁ f ⁻¹ᵁ A ≤ z ⁻¹ᵁ f ⁻¹ᵁ (A ⊓ V) := fun t ht => ⟨ht, hV t⟩
  let read (A : Y.Opens) (s : Γ(M, A)) : Γ(T, z ⁻¹ᵁ f ⁻¹ᵁ A) :=
    T.presheaf.map (homOfLE (hle A)).op (z.app (f ⁻¹ᵁ (A ⊓ V)) (f.app (A ⊓ V)
      (Scheme.Modules.trivializationCoordinate M e (infLERight A V)
        (M.presheaf.map (infLELeft A V).op s))))
  have read_add (A : Y.Opens) (s s' : Γ(M, A)) : read A (s + s') = read A s + read A s' := by
    simp only [read, map_add]
  have res_res {P Q R : T.Opens} (h₁ : Q ≤ P) (h₂ : R ≤ Q) (x : Γ(T, P)) :
      T.presheaf.map (homOfLE h₂).op (T.presheaf.map (homOfLE h₁).op x) =
        T.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have res_id {P : T.Opens} (h : P ≤ P) (x : Γ(T, P)) : T.presheaf.map (homOfLE h).op x = x := by
    exact ConcreteCategory.congr_hom (T.presheaf.map_id (op P)) x
  have nat {A B : Y.Opens} (i : B ⟶ A) (x : Γ(Y, A)) :
      z.app (f ⁻¹ᵁ B) (f.app B (Y.presheaf.map i.op x)) =
        T.presheaf.map (homOfLE (fun t ht => i.le ht : z ⁻¹ᵁ f ⁻¹ᵁ B ≤ z ⁻¹ᵁ f ⁻¹ᵁ A)).op
          (z.app (f ⁻¹ᵁ A) (f.app A x)) := by
    have h1 : f.app B (Y.presheaf.map i.op x) =
        X.presheaf.map ((Opens.map f.base).map i).op (f.app A x) :=
      ConcreteCategory.congr_hom (f.naturality i.op) x
    have h2 (w : Γ(X, f ⁻¹ᵁ A)) : z.app (f ⁻¹ᵁ B) (X.presheaf.map ((Opens.map f.base).map i).op w) =
        T.presheaf.map ((Opens.map z.base).map ((Opens.map f.base).map i)).op (z.app (f ⁻¹ᵁ A) w) :=
      ConcreteCategory.congr_hom (z.naturality ((Opens.map f.base).map i).op) w
    rw [h1, h2]
    rfl
  have read_smul (A : Y.Opens) (r : Γ(Y, A)) (s : Γ(M, A)) :
      read A (r • s) = z.app (f ⁻¹ᵁ A) (f.app A r) * read A s := by
    simp only [read]
    rw [Scheme.Modules.map_smul, LinearEquiv.map_smul, smul_eq_mul, map_mul, map_mul, map_mul]
    congr 1
    rw [nat (infLELeft A V) r, res_res, res_id]
  have read_res {A B : Y.Opens} (i : B ⟶ A) (s : Γ(M, A)) :
      read B (M.presheaf.map i.op s) =
        T.presheaf.map (homOfLE (fun t ht => i.le ht : z ⁻¹ᵁ f ⁻¹ᵁ B ≤ z ⁻¹ᵁ f ⁻¹ᵁ A)).op
          (read A s) := by
    let j : B ⊓ V ⟶ A ⊓ V := homOfLE (inf_le_inf_right V i.le)
    have hM : M.presheaf.map (infLELeft B V).op (M.presheaf.map i.op s) =
        M.presheaf.map j.op (M.presheaf.map (infLELeft A V).op s) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp]
      rfl
    have hc := Scheme.Modules.trivializationCoordinate_map M e (infLERight A V) j
      (M.presheaf.map (infLELeft A V).op s)
    have hj : j ≫ infLERight A V = infLERight B V := Subsingleton.elim _ _
    rw [hj] at hc
    simp only [read]
    rw [hM, hc, nat j, res_res, res_res]
  have read_gen : read V (Scheme.Modules.trivializationGenerator M e) = 1 := by
    have hlr : infLELeft V V = infLERight V V := Subsingleton.elim _ _
    simp only [read]
    rw [hlr, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator, map_one,
      map_one, map_one]
  let ψ : M ⟶ K₂ := ⟨PresheafOfModules.homMk
    { app := fun A => AddCommGrpCat.ofHom (AddMonoidHom.mk' (read A.unop) (read_add A.unop))
      naturality := by
        intro A B i
        ext s
        exact read_res i.unop s }
    (fun A r s => read_smul A.unop r s)⟩
  have hψ (A : Y.Opens) (s : Γ(M, A)) : ψ.app A s = read A s := rfl
  let θ : N ⟶ K₁ := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M K₁).symm ψ
  have hθ (A : Y.Opens) (s : Γ(M, A)) :
      θ.app (f ⁻¹ᵁ A) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app A s) =
        read A s := by
    have h := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M K₁).apply_symm_apply ψ
    rw [Adjunction.homEquiv_unit] at h
    exact congrArg (fun k : M ⟶ K₂ => k.app A s) h
  let gen := Scheme.Modules.trivializationGenerator M e
  let gen' := Scheme.Modules.trivializationGenerator N e'
  let q : Γ(N, f ⁻¹ᵁ V ⊓ V') := N.presheaf.map (infLELeft (f ⁻¹ᵁ V) V').op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app V gen)
  let c := Scheme.Modules.trivializationCoordinate N e' (infLERight (f ⁻¹ᵁ V) V') q
  have hq : q = c • N.presheaf.map (infLERight (f ⁻¹ᵁ V) V').op gen' :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator N e'
      (infLERight (f ⁻¹ᵁ V) V') q
  let Ω : T.Opens := z ⁻¹ᵁ (f ⁻¹ᵁ V ⊓ V')
  have h1 : (show Γ(T, Ω) from θ.app (f ⁻¹ᵁ V ⊓ V') q) = 1 := by
    have hn := ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map θ).naturality_apply
      (infLELeft (f ⁻¹ᵁ V) V').op
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app V gen)
    refine hn.trans ?_
    refine (congrArg (K₁.presheaf.map (infLELeft (f ⁻¹ᵁ V) V').op)
      ((hθ V gen).trans read_gen)).trans ?_
    exact map_one (T.presheaf.map ((Opens.map z.base).map (infLELeft (f ⁻¹ᵁ V) V')).op).hom
  let b : Γ(T, Ω) := θ.app (f ⁻¹ᵁ V ⊓ V') (N.presheaf.map (infLERight (f ⁻¹ᵁ V) V').op gen')
  have h2 : (show Γ(T, Ω) from θ.app (f ⁻¹ᵁ V ⊓ V') q) = z.app (f ⁻¹ᵁ V ⊓ V') c * b :=
    (congrArg (θ.app (f ⁻¹ᵁ V ⊓ V')) hq).trans (Scheme.Modules.Hom.app_smul θ c _)
  exact isUnit_iff_exists_inv.mpr ⟨b, h2.symm.trans h1⟩

end HodgeAtoms
