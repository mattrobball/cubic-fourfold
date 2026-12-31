module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion_dual_transfer
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion_dual_transfer

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G₁" => Grp.X T₀

/-- Specialization at a point is the restriction of the normal linearization
along the corresponding section, with the two projection identifications. -/
theorem bigJFixed_normal_motion_aux {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    [IsLocallyNoetherian Z.left]
    (hσa : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)
    (s : 𝟙_ (Over S) ⟶ (T₀).X) :
    bigJFixedSpecializedNormalMap i hC hσa s =
    letI : Flat (T₀).X.hom := by
      rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
      exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
    let σo : Z ⟶ (T₀).X ⊗ Z := (λ_ Z).inv ≫ (s ▷ Z)
    let σ : Z.left ⟶ ((T₀).X ⊗ Z).left := σo.left
    let a := (ModObj.smul (M := (T₀).X) (X := Z)).left
    let q := (snd (T₀).X Z).left
    have hσq : σ ≫ q = 𝟙 Z.left := by
      have h : σo ≫ snd (T₀).X Z = 𝟙 Z := by simp [σo]
      exact congrArg Over.Hom.left h
    have hσa' : σ ≫ a = 𝟙 Z.left := hσa s
    letI : ModObj (T₀).X (Over.mk Z.hom) := inferInstanceAs (ModObj (T₀).X Z)
    letI : ModObj (T₀).X (Over.mk W.hom) := inferInstanceAs (ModObj (T₀).X W)
    let L := equivariantNormalLinearization (G := (T₀).X) i hC
    (Scheme.Modules.pullbackCongr hσa'.symm).hom.app
        (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
      (Scheme.Modules.pullbackComp σ a).inv.app
        (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
      (Scheme.Modules.pullback σ).map L.pullbackIso.hom ≫
      (Scheme.Modules.pullbackComp σ q).hom.app
        (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
      (Scheme.Modules.pullbackCongr hσq).hom.app
        (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
      (Scheme.Modules.pullbackId Z.left).hom.app
        (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj := by
  rfl

end HodgeAtoms
