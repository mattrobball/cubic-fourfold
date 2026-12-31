module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_loop_restriction_instances

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
open IsLocalRing

open HodgeAtoms.BigJAssembly
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension


local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)

/-- Restricting the lifted torus action along `δ` is restricting the original action along
`δ` followed by the character and the cocharacter. -/
theorem BigJAssembly.zeroInstance (Y : Over S) [ModObj (T).X Y] (δ : T' ⟶ T') :
    (letI : ModObj (T').X Y := liftedTorusModObj Y
     CategoryTheory.Mod.scalarRestriction δ.hom.hom Y) =
      CategoryTheory.Mod.scalarRestriction (δ ≫ chr ≫ cochr).hom.hom Y := by
  rw [liftedTorusModObj_def]
  exact mod_scalarRestriction_comp δ.hom.hom (chr ≫ cochr).hom.hom Y

/-- **The class input on the selected central tower.** On every split of every part of the
tower over a fixed component of the right shape, the class input holds, by its case of no arm. -/
theorem BigJAssembly.zeroClass : ZeroWitness (@Split.ClassInput) := by
  constructor
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun F i _ hfix {Wt} hw V hv {ν} _ _ φ deg hdeg => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro H heq N M
  let : Module (Polynomial ℂ) M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom

  intro b δ bd hb hbd Γ D hinv E emb j res p hp c hcp m₀ d₀ hstable Centre coord
    s e σ d w k I C fin selected fixed hC good hd u free last hl slots ord stable
    Param pack m₁ J hT
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K good ft inc nil H' goodInv X f hit num U idx Y₁ map endpt proper fac src dual leg P
    inv Tuple ev g₀ glue ok I₁ lift C₀ centre arm endpoint D₀ r refineBy frames hχ hm
    t a ee ha tup tower map₀ X₁ totalIdx total δ₀ h P₀ ambient fr R₀ J₀ point q₀ geom num₀
    fixedData tags ψ hglue hgl c₀ g p₀ endpoint₀
  obtain ⟨α, hα, glued⟩ := hgl
  obtain ⟨-, -, -, cover, coeffZ, ζ, -, -, -, -, -, hZ⟩ := ha
  exact BigJAssembly.zeroClassOfFrame Y F i hw V hv hfix δ₀.val δ₀.property hT
    (inst := CategoryTheory.Mod.scalarRestriction δ₀.val.hom.hom Y.over)
    (BigJAssembly.zeroInstance Y.over δ₀.val) r e σ d (frames totalIdx) (hχ totalIdx) _ _ _ _
    (hm totalIdx) _ _ _ _ _ _ _ a ee hZ ψ u _ _ α _ _ glued hglue
    (fun i => ((free i).mp (fun hi => hi.choose.elim0)).1) hα c₀ g p₀ endpoint₀

end HodgeAtoms
