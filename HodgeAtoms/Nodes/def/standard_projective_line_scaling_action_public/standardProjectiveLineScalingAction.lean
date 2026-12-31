module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.standardProjectiveLineScalingActionAffine

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)

local notation "Pline[" B "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)
local notation "scaling" => projectiveLineScalingMorphism (k := k) (index := index)




set_option hygiene false in
local notation "Zbase" => Spec (CommRingCat.of (ULift.{u} ℤ))
set_option hygiene false in
local notation "TorusZ" => TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) (ULift.{u} (Fin 1))


set_option maxHeartbeats 1200000
/-- The relative multiplicative group and its standard scaling action on the projective line,
obtained by base change of the integral standard action. -/
@[instance_reducible, blueprint "def.standard_projective_line_scaling_action"]
noncomputable def standardProjectiveLineScalingAction (B : Scheme.{u}) :
    Σ G : Grp (Over B), ModObj G.X Pline[B] := by
  let Z := Zbase
  let torus := TorusZ
  let f : B ⟶ Z := specULiftZIsTerminal.{u}.from B
  let F := Over.pullback f
  let M := torus.X
  let Y := Pline[Z]
  letI : ModObj M Y := standardProjectiveLineScalingActionAffine
  let G := F.mapGrp.obj torus
  letI act : ModObj G.X (F.obj Y) := (Functor.modObjObj F) M Y
  letI : IsMonHom (Iso.refl G.X).hom := inferInstanceAs (IsMonHom (𝟙 G.X))
  let e : F.obj Y ≅ Pline[B] := by
    let g := terminal.from (Proj 𝒜)
    let b := terminal.from Z
    have h : f ≫ b = terminal.from B := terminal.comp_from f
    change Over.mk (pullback.snd (pullback.fst b g) f) ≅
      Over.mk (pullback.fst (terminal.from B) g)
    rw [← h]
    refine Over.isoMk (pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso b g f) ?_
    simp
  exact ⟨G, ModObj.ofIso (Iso.refl G.X) e⟩


section ProductAction





end ProductAction

end HodgeAtoms
