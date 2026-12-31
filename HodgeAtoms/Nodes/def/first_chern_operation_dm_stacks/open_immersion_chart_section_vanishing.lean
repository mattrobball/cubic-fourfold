module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.open_immersion_chart_section_vanishing_child1
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.open_immersion_chart_section_vanishing_child2
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Vanishing on charts of the open substack in the presence of the fibrewise equivalence: let
`φ : X ⟶ Y` be a morphism of Deligne–Mumford stacks and `j : V ⟶ Y` a representable open
immersion such that the second projection `X ×_Y V ⟶ V` of the 2-fibre product is an equivalence
on every fibre. Let `M` be a sheaf of modules on the structure sheaf of `Y`, `A ⊆ |Y|` open,
and `σ` a morphism of presheaves of sets from the subterminal presheaf `Z_A` to the underlying
presheaf of sets of `M`. If `hVanish` controls the pullback of `σ` to every étale object of `X`
lying over `fPts ⁻¹' B`, then for every étale object `U'` of `V` all of whose scheme points map
under `jPts` into `B`, the induced étale object `U' × j` of `Y` satisfies `σ = 0` at the unique
element of `Z_A(U' × j)`. -/
@[blueprint "open_immersion_chart_section_vanishing"]
theorem open_immersion_chart_section_vanishing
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
        (0 : (rationalSectionPullbackTarget φ hX hY M).val.presheaf.obj (op W)))
    (U' : AlgebraicSpaceEtaleObject V.toSchPseudofunctor)
    (h_et : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.vcomp U'.v j))
    (hU'B : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U'.V) (t : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) t) ∈ B)
    (hU'pts : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U'.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
          (Pseudofunctor.StrongTrans.vcomp U'.v j)) t ∈ A) :
    σ.app (op ⟨U'.V, Pseudofunctor.StrongTrans.vcomp U'.v j, h_et⟩) ⟨⟨hU'pts⟩⟩ =
      (0 : M.val.presheaf.obj
        (op ⟨U'.V, Pseudofunctor.StrongTrans.vcomp U'.v j, h_et⟩)) := by
  have hjEt : IsRepresentableWith (HoldsViaSome @Etale) j := by
    have hj' := (representableOpenImmersion_iff j).mp hj
    rw [isRepresentableWith_iff] at hj' ⊢
    refine ⟨hj'.1, hj'.2.1, fun T t => ?_⟩
    obtain ⟨R, U, e, hOpen⟩ := hj'.2.2 T t
    refine ⟨R, ?_⟩
    refine (holdsViaSome_iff_exists R.toBase).mpr
      ⟨⟨U, e.inv, EtaleAtlas.of_isIso e.inv⟩, ?_⟩
    haveI := hOpen
    infer_instance
  obtain ⟨w, hw, hW, hChart⟩ :=
    openImmersionChartSectionVanishing_child1 φ j hjEt hEq fPts hfPtsEq jPts hjPtsEq B
      U' hU'B
  exact openImmersionChartSectionVanishing_child2 hX hY hV φ j hj hEq fPts hfPtsEq jPts hjPtsEq
    M A hAOpen σ B hBA hVanish U' h_et hU'B hU'pts w hw hChart hW

end HodgeAtoms.Stack
