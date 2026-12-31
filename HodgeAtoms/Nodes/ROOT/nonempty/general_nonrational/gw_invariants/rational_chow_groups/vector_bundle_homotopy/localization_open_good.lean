module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The complementary open substack of a closed substack of a separated Deligne–Mumford
stack of finite type over a field, viewed as a stack over the field, is itself
Deligne–Mumford, separated and of finite type over the field. -/
@[blueprint "localization_open_good"]
theorem chowLocalizationOpenGood
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1 := by
  let P := Z₀.openComplementObjects X.X
  have hPstack : P.fullsubcategory.IsStack Scheme.fppfTopology :=
    Z₀.openComplement_isStack X.X
  have hOpen := chowLocalizationOpenComplementRepresentable X Z₀
  have hDiagSep := HodgeAtoms.Stack.IntegralSubstack.fullSubstack_diag_and_separated
    (Z := X) P hPstack hX.2.1
  have hOpenWitness : ∀ (T : Scheme.{u})
      (t : (schemeStack T).Hom X.X),
      ∃ (V : Scheme.{u}) (j : V ⟶ T), IsOpenImmersion j ∧
        ∃ (R : SpaceRep P.ι t) (e : R.space ≅ yoneda.obj V),
          e.inv ≫ R.toBase = yoneda.map j := by
    intro T t
    obtain ⟨R, hR⟩ := hOpen.2.2 T t
    obtain ⟨V, e, hV⟩ := hR
    let j : V ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
    refine ⟨V, j, hV, R, e, ?_⟩
    simp [j]
    rfl
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hX.1.exists_etale_atlas
  obtain ⟨V₀, j₀, _, R₀, e₀, he₀⟩ := hOpenWitness U₀ p₀
  obtain ⟨pU, _, hrepU⟩ :=
    HodgeAtoms.Stack.IntegralSubstack.fullSubstack_pullback_atlas
      (Z := X) P hPstack p₀ j₀ R₀ e₀ he₀
  have hEtU := hrepU _ hEt₀
  have hSurjU := hrepU _ hSurj₀
  have hAlg : IsAlgebraicStack (Z₀.openComplement X).1.X := by
    refine ⟨hDiagSep.1, ⟨{
      U := V₀
      map := pU
      isSmooth := ⟨hEtU.1, hEtU.2.1, fun T t => by
        obtain ⟨R, π, hπ⟩ := hEtU.2.2 T t
        exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      isSurjective := hSurjU }⟩⟩
  have hDM : IsDeligneMumford (Z₀.openComplement X).1.X :=
    ⟨hAlg, V₀, pU, hEtU, hSurjU⟩
  have hSeparated : dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 :=
    hDiagSep.2 hAlg
  obtain ⟨_, A, hqcA, hlftA⟩ := hX.2.2
  obtain ⟨V₁, j₁, hj₁, R₁, e₁, he₁⟩ := hOpenWitness A.U A.map
  obtain ⟨pAU, hstrAU, hrepAU⟩ :=
    HodgeAtoms.Stack.IntegralSubstack.fullSubstack_pullback_atlas
      (Z := X) P hPstack A.map j₁ R₁ e₁ he₁
  let AU : SmoothAtlas (Z₀.openComplement X).1.X.toSchPseudofunctor :=
    { U := V₁
      map := pAU
      isSmooth := hrepAU _ A.isSmooth
      isSurjective := hrepAU _ A.isSurjective }
  have hstrAU' : (Z₀.openComplement X).1.str
      ((pAU.app (.mk (op V₁))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V₁ ⟶ V₁)) from ⟨⟨𝟙 _⟩⟩)) =
      j₁ ≫ X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := hstrAU
  have hlocNoeth : IsLocallyNoetherian A.U := by
    letI : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
    letI : LocallyOfFiniteType
        (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hlftA
    exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian
      (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
  have hqcj : QuasiCompact j₁ := by
    letI : IsLocallyNoetherian A.U := hlocNoeth
    letI : IsOpenImmersion j₁ := hj₁
    infer_instance
  have hFiniteType : dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1 := by
    refine ⟨hAlg, AU, ?_, ?_⟩
    · change QuasiCompact ((Z₀.openComplement X).1.str
        ((pAU.app (.mk (op V₁))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V₁ ⟶ V₁)) from ⟨⟨𝟙 _⟩⟩)))
      rw [hstrAU']
      letI : QuasiCompact j₁ := hqcj
      letI : QuasiCompact (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hqcA
      infer_instance
    · change LocallyOfFiniteType ((Z₀.openComplement X).1.str
        ((pAU.app (.mk (op V₁))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V₁ ⟶ V₁)) from ⟨⟨𝟙 _⟩⟩)))
      rw [hstrAU']
      letI : LocallyOfFiniteType j₁ := inferInstance
      letI : LocallyOfFiniteType (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hlftA
      infer_instance
  exact ⟨hDM, hSeparated, hFiniteType⟩

end HodgeAtoms.Stack
