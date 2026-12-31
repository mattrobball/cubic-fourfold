module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.etale_object_factor_open_immersion
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sigma_vanishing_transport_etale_site_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_iso_of_iso_underlying
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.open_immersion_chart_section_vanishing
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Descent of section vanishing over an open substack along a morphism of Deligne–Mumford stacks
that is an equivalence over that open: let `φ : X ⟶ Y` be a morphism of Deligne–Mumford stacks,
`j : V ⟶ Y` a representable open immersion from a Deligne–Mumford stack whose second fibre-product
projection `X ×_Y V ⟶ V` is an equivalence on every fibre, `fPts` and `jPts` point maps compatible
with `pointOfScheme` along `φ` and `j`, `M` an `O_Y`-module sheaf, `A ⊆ |Y|` an open subset, and
`σ : Z_A ⟶ |M|` a compatible family of sections of `M` over `A`. For any subset `B ⊆ A` contained
in the range of `jPts`, if the pulled-back sheaf morphism `f⁻¹(a σ) ≫ η : f⁻¹(a Z_A) ⟶ |f^* M|`
sends the unique section of `f⁻¹(a Z_A)` to `0` on every étale object of `X` lying over
`fPts ⁻¹' B`, then `σ` vanishes on every étale object of `Y` lying over `B`. -/
@[blueprint "normalization_pullback_germ_zero"]
theorem openEquivalence_section_vanishing_descent
    {X Y V : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    (hV : IsDeligneMumford V)
    (φ : StackInGroupoids.Hom X Y)
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j)
    (hEq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨b⟩).toFunctor.IsEquivalence)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s)
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (A : Set (dmFiniteTypeProperStacks.points Y))
    (hAOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A)
    (σ : denseOpenSubterminal Y A ⟶
      ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
          (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y).hom).obj M))).obj)
    (B : Set (dmFiniteTypeProperStacks.points Y))
    (hBA : B ⊆ A)
    (hBV : B ⊆ Set.range jPts)
    (hVanish : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (hW : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t ∈ fPts ⁻¹' B),
      ((((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
          (((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).homEquiv
            _ _).symm σ)).hom ≫
        rationalSectionPullbackUnit φ hX hY M).app (op W)
          (Classical.choice
            (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq A hAOpen W
              (fun T g t => hBA (hW T g t)))).default :
        (rationalSectionPullbackTarget φ hX hY M).val.presheaf.obj (op W)) =
        (0 : (rationalSectionPullbackTarget φ hX hY M).val.presheaf.obj (op W))) :
    ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (hU : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) U.v) t ∈ B),
      (σ.app (op U) ⟨⟨fun T g t => hBA (hU T g t)⟩⟩ : M.val.presheaf.obj (op U)) =
        (0 : M.val.presheaf.obj (op U)) := by
  intro U hU
  obtain ⟨U', h_et, e, heφ, hU'B⟩ :=
    etale_object_factor_open_immersion j hj jPts hjPtsEq B hBV U hU
  have hU'pts : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U'.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (Pseudofunctor.StrongTrans.vcomp U'.v j)) t ∈ A := by
    intro T g t
    have h1 := hU'B T g t
    rw [hjPtsEq T (Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) t] at h1
    have ofObj_iso : ∀ {z z' : Y.toSchPseudofunctor.obj (.mk (op T))}
        (i : z ≅ z'), StackPoints.ofObj z t = StackPoints.ofObj z' t := by
      intro z z' i
      apply Quot.sound
      exact ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
        ⟨(Y.toSchPseudofunctor.map (𝟙 (Spec (T.residueField t))).op.toLoc).toFunctor.mapIso
          ((Y.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso i)⟩⟩
    have h2 : dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (Pseudofunctor.StrongTrans.vcomp U'.v j)) t =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) j) t :=
      ofObj_iso ((Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v j).symm
          ⟨op T⟩)).app
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    rw [h2]
    exact hBA h1
  have h₁ := open_immersion_chart_section_vanishing hX hY hV φ j hj hEq fPts hfPtsEq jPts hjPtsEq
    M A hAOpen σ B hBA hBV hVanish U' h_et hU'B hU'pts
  let U₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨U'.V, Pseudofunctor.StrongTrans.vcomp U'.v j, h_et⟩
  let eM : U₁ ⟶ U := e
  haveI : IsIso eM := chart_iso_of_iso_underlying eM heφ
  let eIso : U₁ ≅ U := ⟨eM, inv eM, by simp, by simp⟩
  have hZ : ∀ V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ,
      Subsingleton ((denseOpenSubterminal Y A).obj V) := by
    intro V
    apply Subsingleton.intro
    intro a b
    cases a with | up a => cases b with | up b => cases a with | up a => cases b with | up b => rfl
  exact sigma_vanishing_transport_etale_site_iso
    (denseOpenSubterminal Y A) hZ
    (((SheafOfModules.toSheaf _).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj M)).obj)
    σ eIso ⟨⟨hU'pts⟩⟩ ⟨⟨fun T g t => hBA (hU T g t)⟩⟩ h₁

end HodgeAtoms.Stack
