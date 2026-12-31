module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.AkmwToroidalGmAction
import all HodgeAtoms.Nodes.Concepts.AkmwToroidalGmAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action.api
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Toroidal actions from charts on affine neighbourhoods
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ)

/-- Transport of a chart along open immersions `i : V ⟶ W` and `j : Q' ⟶ Q` such that `V` is the
inverse image of `Q'`: the chart is defined on the inverse image of the range of `j`. -/
private theorem exists_chart_on_opensRange {W Q V Q' Y QY : Scheme.{0}} {π : W ⟶ Q} {π' : V ⟶ Q'}
    {i : V ⟶ W} {j : Q' ⟶ Q} [IsOpenImmersion j] (h : IsPullback i π' π j) {φ : V ⟶ Y}
    {g : Q' ⟶ QY} {qY : Y ⟶ QY} (hP : IsPullback φ π' qY g) [Etale φ] [Etale g] :
    ∃ (f : (π ⁻¹ᵁ j.opensRange).toScheme ⟶ V) (e : j.opensRange.toScheme ⟶ Q'),
      f ≫ i = (π ⁻¹ᵁ j.opensRange).ι ∧ e ≫ j = j.opensRange.ι ∧ Etale (e ≫ g) ∧ Etale (f ≫ φ) ∧
      IsPullback (f ≫ φ) (π ∣_ j.opensRange) qY (e ≫ g) := by
  have he : j.isoOpensRange.inv ≫ j = j.opensRange.ι := by simp
  have h1 : IsPullback (π ⁻¹ᵁ j.opensRange).ι (π ∣_ j.opensRange) π (j.isoOpensRange.inv ≫ j) :=
    he ▸ (isPullback_morphismRestrict π j.opensRange).flip
  let f := h.lift (π ⁻¹ᵁ j.opensRange).ι ((π ∣_ j.opensRange) ≫ j.isoOpensRange.inv) (by
    rw [Category.assoc]
    exact h1.w)
  have hf : f ≫ i = (π ⁻¹ᵁ j.opensRange).ι := h.lift_fst _ _ _
  have hf' : f ≫ π' = (π ∣_ j.opensRange) ≫ j.isoOpensRange.inv := h.lift_snd _ _ _
  have h2 : IsPullback f (π ∣_ j.opensRange) π' j.isoOpensRange.inv :=
    IsPullback.of_right (h₁₁ := f) (h₁₂ := i) (by rw [hf]; exact h1) hf' h
  have hfe : IsIso f := h2.isIso_fst_of_isIso
  exact ⟨f, j.isoOpensRange.inv, hf, he, inferInstance, inferInstance, h2.paste_horiz hP⟩

/-- An action with an affine good quotient `π : W ⟶ Q` is toroidal for an open `U` if every closed
point of `W` lies in an affine open equivariant `V`, the inverse image of an affine open of `Q`,
with an equivariant étale morphism to an affine toric variety, on which `𝔾ₘ` acts through a subgroup
of the torus, such that the morphism is the base change of an étale morphism of the quotients and
the preimage of the torus is `U ∩ V`. -/
theorem akmwToroidalGmAction_of_charts (W : Over 𝐒) [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] (U : W.left.Opens) (actW : ModObj 𝔾 W)
    (Q : Over 𝐒) [IsIntegral Q.left] [IsSeparated Q.hom] [LocallyOfFiniteType Q.hom]
    [QuasiCompact Q.hom] (pi : W ⟶ Q) (hpi : actW.smul ≫ pi = snd 𝔾 W ≫ pi)
    (hgood : affineGoodQuotient 𝔾 W Q actW pi hpi)
    (H : ∀ p : W.left, IsClosed ({p} : Set W.left) →
      ∃ (V QV : Over 𝐒) (_ : IsAffine QV.left) (_ : ModObj 𝔾 V) (i : V ⟶ W) (j : QV ⟶ Q)
        (π : V ⟶ QV) (_ : IsModHom 𝔾 i) (_ : IsOpenImmersion i.left) (_ : IsOpenImmersion j.left)
        (_ : IsPullback i.left π.left pi.left j.left) (_ : p ∈ Set.range i.left)
        (Y : ToricVarietyOver 𝐒) (_ : IsAffine Y.X.left)
        (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X) (_ : IsMonHom sub)
        (_ : Mono sub) (QY : Over 𝐒) (_ : IsAffine QY.left) (_ : IsIntegral QY.left)
        (_ : LocallyOfFiniteType QY.hom) (actY : ModObj 𝔾 Y.X)
        (_ : actY = (let := Y.action; Mod.scalarRestriction sub Y.X))
        (qY : Y.X ⟶ QY) (hqY : actY.smul ≫ qY = snd 𝔾 Y.X ≫ qY)
        (_ : affineGoodQuotient 𝔾 Y.X QY actY qY hqY) (θ : V ⟶ Y.X) (g : QV ⟶ QY),
        IsModHom 𝔾 θ ∧ Etale θ.left ∧ Etale g.left ∧ IsPullback θ.left π.left qY.left g.left ∧
        ∀ v : V.left, θ.left v ∈ Set.range Y.embedding.left ↔ i.left v ∈ U) :
    akmwToroidalGmAction W U actW Q pi hpi hgood := by
  have key : ∀ p : W.left, IsClosed ({p} : Set W.left) →
      ∃ chart : ToroidalChartAtPoint W U p,
        locallyToricGmActionOnChart ℂ W actW Q pi p chart.chart := by
    intro p hp
    obtain ⟨V, QV, hQV, actV, i, j, π, himod, hio, hjo, hsq, ⟨v, rfl⟩, Y, hY, sub, hsub, hmono, QY,
      hQ₁, hQ₂, hQ₃, actY, hactY, qY, hqY, hgoodY, θ, g, hθ, hθe, hge, hP, htor⟩ := H p hp
    obtain ⟨f, e, hf, he, het, hft, hfin⟩ := exists_chart_on_opensRange hsq hP
    have hv : i.left v ∈ pi.left ⁻¹ᵁ j.left.opensRange :=
      ⟨π.left v, (congrArg (fun k : V.left ⟶ Q.left => k v) hsq.w).symm⟩
    have hη : (f ≫ θ.left) ≫ Y.X.hom = (pi.left ⁻¹ᵁ j.left.opensRange).ι ≫ W.hom := by
      rw [Category.assoc, Over.w θ, ← Over.w i, ← Category.assoc, hf]
    refine ⟨⟨_, fun x => ?_⟩, locallyToricGmActionOnChart_of_isPullback ℂ W actW Q pi hpi hgood _
      j.left.opensRange (isAffineOpen_opensRange j.left) hv Y hY sub hsub hmono QY hQ₁ hQ₂
      inferInstance hQ₃ inferInstance actY hactY qY hqY hgoodY (f ≫ θ.left) hη (e ≫ g.left) (by
        rw [Category.assoc, Over.w g, ← Over.w j, ← Category.assoc, he]) hft het hfin
      fun act' hact' => ?_⟩
    · refine Iff.trans ?_ (htor (f x)).symm
      exact iff_of_eq (congrArg (· ∈ U)
        (congrArg (fun k : (pi.left ⁻¹ᵁ j.left.opensRange).toScheme ⟶ W.left => k x) hf).symm)
    · let F : Over.mk ((pi.left ⁻¹ᵁ j.left.opensRange).ι ≫ W.hom) ⟶ V := Over.homMk f (by
        change f ≫ V.hom = _
        rw [← Over.w i, ← Category.assoc]
        exact congrArg (· ≫ W.hom) hf)
      have hF : F ≫ i = Over.homMk (pi.left ⁻¹ᵁ j.left.opensRange).ι rfl :=
        Over.OverMorphism.ext hf
      have hmonoi : Mono i := Over.mono_of_mono_left _
      have hFi : IsModHom 𝔾 (F ≫ i) := by
        rw [hF]
        exact hact'
      have hFmod : IsModHom 𝔾 F := by
        rw [TauCeti.isModHom_iff_map_smul]
        intro T t y
        rw [← cancel_mono i, Category.assoc, IsModHom.map_smul, IsModHom.map_smul, Category.assoc]
      exact inferInstanceAs (IsModHom 𝔾 (F ≫ θ))
  exact ⟨fun p hp => ⟨(key p hp).choose⟩, key⟩

end HodgeAtoms
