module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The identification of the split torus over `Spec ℂ` indexed by `ULift (Fin n)` with
Tau Ceti's rank-`n` split torus over `Spec ℂ`, as used by `ToricVariety.toToricVarietyOver`. -/
noncomputable def eTop (n : ℕ) :
    splitTorusOver 𝐒 (ULift.{0} (Fin n)) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin n) :=
  splitTorusOverSpecIso ℂ (ULift.{0} (Fin n)) ≪≫
    { hom := TauCeti.SplitTorus.ofLinearMap ℂ
        (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.ulift.{0} (α := Fin n))).toLinearMap
      inv := TauCeti.SplitTorus.ofLinearMap ℂ
        (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.ulift.{0} (α := Fin n))).symm.toLinearMap
      hom_inv_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id]
      inv_hom_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id] }

theorem toOver_embedding (X : ToricVariety) :
    X.toToricVarietyOver.embedding =
      (Grp.forget (Over 𝐒)).map (eTop X.rank).hom ≫ X.embedding := by
  rfl

theorem toOver_smul (X : ToricVariety) :
    X.toToricVarietyOver.action.smul =
      (((Grp.forget (Over 𝐒)).map (eTop X.rank).hom) ▷ X.X) ≫ X.action.smul := by
  rfl

/-- A cartesian square in the slice category over `𝐒` is cartesian in schemes. -/
theorem isPullback_left_of_over {A B C D : Over 𝐒} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {k : C ⟶ D} (sq : IsPullback f g h k) :
    IsPullback f.left g.left h.left k.left :=
  (Stacks.CategoryTheory.Over.isPullback_iff_left f g h k sq.w).mp sq

/-- The componentwise action on a pullback of equivariant morphisms: its cartesian
squares over the action and over the projection of each factor. -/
theorem isPullback_w_fst_snd {G X0 X1 X2 P : Over 𝐒} [GrpObj G] [ModObj G X0] [ModObj G X1]
    [ModObj G X2] {t1 : X1 ⟶ X0} {t2 : X2 ⟶ X0} [IsModHom G t1] [IsModHom G t2]
    {fstP : P ⟶ X1} {sndP : P ⟶ X2} (sqP : IsPullback fstP sndP t1 t2)
    (hcomm : ((G ◁ fstP) ≫ γ[G, X1]) ≫ t1 = ((G ◁ sndP) ≫ γ[G, X2]) ≫ t2) :
    IsPullback (sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2]) hcomm) (G ◁ fstP)
        fstP γ[G, X1] ∧
      IsPullback (sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2]) hcomm) (G ◁ sndP)
        sndP γ[G, X2] ∧
      IsPullback (sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2]) hcomm)
        (G ◁ (fstP ≫ t1)) (fstP ≫ t1) γ[G, X0] := by
  set w := sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2]) hcomm with hw
  have hw_fst : w ≫ fstP = (G ◁ fstP) ≫ γ[G, X1] := sqP.lift_fst _ _ _
  have hw_snd : w ≫ sndP = (G ◁ sndP) ≫ γ[G, X2] := sqP.lift_snd _ _ _
  have sq1 := equivariant_smul_square_over (G := G) t1
  have sq2 := equivariant_smul_square_over (G := G) t2
  have paste1 := (isPullback_whiskerLeft G sqP).paste_vert sq2
  have s1 := paste1.flip
  have hsmul1 : (G ◁ t1) ≫ γ[G, X0] = γ[G, X1] ≫ t1 :=
    (IsModHom.smul_hom : γ[G, X1] ≫ t1 = (G ◁ t1) ≫ γ[G, X0]).symm
  rw [← hw_snd, hsmul1] at s1
  have wfst : IsPullback w (G ◁ fstP) fstP γ[G, X1] :=
    IsPullback.of_right s1 hw_fst sqP.flip
  have paste2 := (isPullback_whiskerLeft G sqP.flip).paste_vert sq1
  have s2 := paste2.flip
  have hsmul2 : (G ◁ t2) ≫ γ[G, X0] = γ[G, X2] ≫ t2 :=
    (IsModHom.smul_hom : γ[G, X2] ≫ t2 = (G ◁ t2) ≫ γ[G, X0]).symm
  rw [← hw_fst, hsmul2] at s2
  have wsnd : IsPullback w (G ◁ sndP) sndP γ[G, X2] :=
    IsPullback.of_right s2 hw_snd sqP
  have w0 := wfst.paste_vert sq1.flip
  rw [← whiskerLeft_comp] at w0
  exact ⟨wfst, wsnd, w0⟩

/-- Restricting a torus action to the torus along an isomorphism of tori is equivariant:
the embedding square for a monoid homomorphism of tori. -/
theorem smul_comp_embedding {G T X : Over 𝐒} [GrpObj G] [GrpObj T] [ModObj T X]
    (ψ : G ⟶ T) [IsMonHom ψ] (emb : T ⟶ X) (k : G ⟶ X) (hk : k = ψ ≫ emb)
    (hext : (T ◁ emb) ≫ γ[T, X] = μ[T] ≫ emb) :
    (G ◁ k) ≫ ((ψ ▷ X) ≫ γ[T, X]) = μ[G] ≫ k := by
  rw [hk]
  calc (G ◁ (ψ ≫ emb)) ≫ ((ψ ▷ X) ≫ γ[T, X])
      = (G ◁ ψ) ≫ (G ◁ emb) ≫ (ψ ▷ X) ≫ γ[T, X] := by
        rw [whiskerLeft_comp]; simp only [Category.assoc]
    _ = (G ◁ ψ) ≫ (ψ ▷ T) ≫ (T ◁ emb) ≫ γ[T, X] := by
        rw [← Category.assoc (G ◁ emb) (ψ ▷ X) γ[T, X], whisker_exchange]
        simp only [Category.assoc]
    _ = (G ◁ ψ) ≫ (ψ ▷ T) ≫ μ[T] ≫ emb := by
        rw [hext]
    _ = ((ψ ⊗ₘ ψ) ≫ μ[T]) ≫ emb := by
        rw [← Category.assoc (G ◁ ψ) (ψ ▷ T) (μ[T] ≫ emb), ← tensorHom_def']
        simp only [Category.assoc]
    _ = μ[G] ≫ ψ ≫ emb := by
        rw [← IsMonHom.mul_hom]; simp only [Category.assoc]

/-- The square of multiplication and the second projection for a morphism out of a group
object: pulling the second projection back along `G ◁ f` gives `f`. -/
theorem isPullback_snd_comp {G P : Over 𝐒} [GrpObj G] (f : G ⟶ P) :
    IsPullback (snd G G) (G ◁ f) f (snd G P) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => lift (s.snd ≫ fst G P) s.fst) (fun s => by simp) (fun s => ?_) (fun s => ?_)⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · calc (lift (s.snd ≫ fst G P) s.fst ≫ (G ◁ f)) ≫ snd G P
          = s.fst ≫ f := by simp
        _ = s.snd ≫ snd G P := s.condition
  · intro m hm1 hm2
    apply CartesianMonoidalCategory.hom_ext
    · calc m ≫ fst G G = m ≫ (G ◁ f) ≫ fst G P := by simp
        _ = s.snd ≫ fst G P := by simp only [← Category.assoc, hm2]
        _ = lift (s.snd ≫ fst G P) s.fst ≫ fst G G := by simp
    · calc m ≫ snd G G = s.fst := hm1
        _ = lift (s.snd ≫ fst G P) s.fst ≫ snd G G := by simp

/-- The second projection square on the source: pulling the projection `G x X -> X` back
along `G x pi` gives `pi`, for any morphism `pi : P -> X` in a cartesian monoidal category. -/
theorem isPullback_snd_right {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G P X : C} (π : P ⟶ X) : IsPullback (snd G P) (G ◁ π) π (snd G X) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => lift (s.snd ≫ fst G X) s.fst) (fun s => by simp) (fun s => ?_) (fun s => ?_)⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · calc (lift (s.snd ≫ fst G X) s.fst ≫ (G ◁ π)) ≫ snd G X
          = s.fst ≫ π := by simp
        _ = s.snd ≫ snd G X := s.condition
  · intro m hm1 hm2
    apply CartesianMonoidalCategory.hom_ext
    · calc m ≫ fst G P = m ≫ (G ◁ π) ≫ fst G X := by simp
        _ = s.snd ≫ fst G X := by simp only [← Category.assoc, hm2]
        _ = lift (s.snd ≫ fst G X) s.fst ≫ fst G P := by simp
    · calc m ≫ snd G P = s.fst := hm1
        _ = lift (s.snd ≫ fst G X) s.fst ≫ snd G P := by simp

/-- Composing the top map of a cartesian square with an identity on the bottom right:
for an isomorphism `psi`, the square of `psi`, `psi` followed by `f`, `f` and the identity
is cartesian. -/
theorem isPullback_comp_id {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G T P : C} (ψ : G ⟶ T) [IsIso ψ] (f : T ⟶ P) :
    IsPullback ψ (ψ ≫ f) f (𝟙 P) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => s.fst ≫ inv ψ) (fun s => ?_) (fun s => ?_) (fun s => ?_)⟩⟩
  · simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · calc (s.fst ≫ inv ψ) ≫ (ψ ≫ f) = s.fst ≫ f := by
          rw [Category.assoc s.fst (inv ψ) (ψ ≫ f), ← Category.assoc (inv ψ) ψ f,
            IsIso.inv_hom_id, Category.id_comp]
      _ = s.snd := by rw [s.condition, Category.comp_id]
  · intro m hm1 hm2
    calc m = (m ≫ ψ) ≫ inv ψ := by
          rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      _ = s.fst ≫ inv ψ := by rw [hm1]

/-- Equivariance of a morphism for actions transported along torus homomorphisms:
if `psi_i = psi_0` followed by `fi`, `fi` followed by `fh` is the identity, and the
morphism is equivariant along `fh`, then it is equivariant for the transported actions. -/
theorem equivariant_comp_scalar {G T0 Ti X0 Xi : Over 𝐒} [GrpObj G] [MonObj T0] [MonObj Ti]
    [ModObj T0 X0] [ModObj Ti Xi] {ψ0 : G ⟶ T0} {ψi : G ⟶ Ti} {fi : T0 ⟶ Ti} {fh : Ti ⟶ T0}
    {ti : Xi ⟶ X0} (hψi : ψi = ψ0 ≫ fi) (hfi : fi ≫ fh = 𝟙 T0)
    (heq : (fh ⊗ₘ ti) ≫ γ[T0, X0] = γ[Ti, Xi] ≫ ti) :
    (ψi ▷ Xi) ≫ γ[Ti, Xi] ≫ ti = (G ◁ ti) ≫ ((ψ0 ▷ X0) ≫ γ[T0, X0]) := by
  calc (ψi ▷ Xi) ≫ γ[Ti, Xi] ≫ ti
      = (ψ0 ▷ Xi) ≫ ((T0 ◁ ti) ≫ γ[T0, X0]) := by
        rw [hψi, comp_whiskerRight]
        simp only [Category.assoc]
        rw [← heq, ← MonoidalCategory.tensorHom_id fi Xi,
          ← Category.assoc (fi ⊗ₘ 𝟙 Xi) (fh ⊗ₘ ti) γ[T0, X0],
          tensorHom_comp_tensorHom, hfi, Category.id_comp, MonoidalCategory.id_tensorHom]
    _ = (G ◁ ti) ≫ ((ψ0 ▷ X0) ≫ γ[T0, X0]) := by
        rw [← Category.assoc (ψ0 ▷ Xi) (T0 ◁ ti) γ[T0, X0], ← whisker_exchange,
          Category.assoc]

/-- The componentwise action on a pullback of equivariant morphisms, as a module
object structure. -/
@[instance_reducible]
noncomputable def modObj_pullback_lift_sqP {G X0 X1 X2 P : Over 𝐒} [GrpObj G] [ModObj G X0]
    [ModObj G X1] [ModObj G X2] {t1 : X1 ⟶ X0} {t2 : X2 ⟶ X0} [IsModHom G t1]
    [IsModHom G t2] {fstP : P ⟶ X1} {sndP : P ⟶ X2} (sqP : IsPullback fstP sndP t1 t2)
    (hcomm : ((G ◁ fstP) ≫ γ[G, X1]) ≫ t1 = ((G ◁ sndP) ≫ γ[G, X2]) ≫ t2) :
    ModObj G P where
  smul := sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2]) hcomm
  one_smul := by
    refine sqP.hom_ext ?_ ?_ <;> simp only [Category.assoc, sqP.lift_fst, sqP.lift_snd]
    · calc (η[G] ▷ P) ≫ (G ◁ fstP) ≫ γ[G, X1]
          = ((𝟙_ (Over 𝐒) ◁ fstP) ≫ (η[G] ▷ X1)) ≫ γ[G, X1] := by
            rw [← Category.assoc, ← whisker_exchange]
        _ = (𝟙_ (Over 𝐒) ◁ fstP) ≫ (λ_ X1).hom :=
            (Category.assoc _ _ _).trans
              (congrArg ((𝟙_ (Over 𝐒) ◁ fstP) ≫ ·) (ModObj.one_smul (M := G) (X := X1)))
        _ = (λ_ P).hom ≫ fstP := MonoidalCategory.leftUnitor_naturality fstP
    · calc (η[G] ▷ P) ≫ (G ◁ sndP) ≫ γ[G, X2]
          = ((𝟙_ (Over 𝐒) ◁ sndP) ≫ (η[G] ▷ X2)) ≫ γ[G, X2] := by
            rw [← Category.assoc, ← whisker_exchange]
        _ = (𝟙_ (Over 𝐒) ◁ sndP) ≫ (λ_ X2).hom :=
            (Category.assoc _ _ _).trans
              (congrArg ((𝟙_ (Over 𝐒) ◁ sndP) ≫ ·) (ModObj.one_smul (M := G) (X := X2)))
        _ = (λ_ P).hom ≫ sndP := MonoidalCategory.leftUnitor_naturality sndP
  mul_smul := by
    refine sqP.hom_ext ?_ ?_ <;> simp only [Category.assoc, sqP.lift_fst, sqP.lift_snd]
    · calc (μ[G] ▷ P) ≫ (G ◁ fstP) ≫ γ[G, X1]
          = ((G ⊗ G) ◁ fstP) ≫ (μ[G] ▷ X1) ≫ γ[G, X1] := by
            rw [← Category.assoc, ← whisker_exchange, Category.assoc]
        _ = (α_ G G P).hom ≫ (G ◁ sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2])
              hcomm) ≫ (G ◁ fstP) ≫ γ[G, X1] := by
            simp [ModObj.mul_smul, ← whiskerLeft_comp_assoc, sqP.lift_fst,
              whiskerLeft_comp_assoc]
            rw [← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
              sqP.lift_fst]
    · calc (μ[G] ▷ P) ≫ (G ◁ sndP) ≫ γ[G, X2]
          = ((G ⊗ G) ◁ sndP) ≫ (μ[G] ▷ X2) ≫ γ[G, X2] := by
            rw [← Category.assoc, ← whisker_exchange, Category.assoc]
        _ = (α_ G G P).hom ≫ (G ◁ sqP.lift ((G ◁ fstP) ≫ γ[G, X1]) ((G ◁ sndP) ≫ γ[G, X2])
              hcomm) ≫ (G ◁ sndP) ≫ γ[G, X2] := by
            simp [ModObj.mul_smul, ← whiskerLeft_comp_assoc, sqP.lift_snd,
              whiskerLeft_comp_assoc]
            rw [← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
              sqP.lift_snd]

end HodgeAtoms
