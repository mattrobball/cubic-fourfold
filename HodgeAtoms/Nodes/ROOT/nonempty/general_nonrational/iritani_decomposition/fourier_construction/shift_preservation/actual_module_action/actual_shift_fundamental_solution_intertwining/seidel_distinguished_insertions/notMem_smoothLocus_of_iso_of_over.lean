module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A point of a source scheme over `S` whose image in the target scheme of an isomorphism
over `S` is not in the smooth locus, is not in the smooth locus itself. Smoothness at a point
is detected by the stalk map of the structure morphism, and the stalk map of an isomorphism
over `S`, composed with the structure map, differs from the source structure map's stalk map
only by a base stalk isomorphism, which does not affect formal smoothness (it respects
isomorphisms). -/
theorem notMem_smoothLocus_of_iso_of_over {S X Y : Scheme.{u}}
    (fA : X ⟶ S) (fB : Y ⟶ S)
    [LocallyOfFinitePresentation fA] [LocallyOfFinitePresentation fB]
    (e : X ≅ Y) (he : e.hom ≫ fB = fA) {x : X}
    (hx : x ∉ fA.smoothLocus) : e.hom x ∉ fB.smoothLocus := by
  rw [Scheme.Hom.mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra] at hx
  rw [Scheme.Hom.mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra]
  intro hfs
  -- the stalk isomorphism of `S` along the point equality; the source stalk map factors
  -- through it, and the factorization exhibits formal smoothness on either side
  have hcomp := Scheme.Hom.stalkMap_comp e.hom fB x
  have hcongr := Scheme.Hom.stalkMap_congr_hom fA (e.hom ≫ fB) he.symm x
  have hmapHom := congrArg CommRingCat.Hom.hom hcongr
  have hcancelLeft {hs : S.presheaf.stalk (fA x) ≅ S.presheaf.stalk ((e.hom ≫ fB) x)} :
      (hs.hom ≫ (e.hom ≫ fB).stalkMap x).hom.FormallySmooth ↔
        ((e.hom ≫ fB).stalkMap x).hom.FormallySmooth :=
    RingHom.FormallySmooth.respectsIso.cancel_left_isIso hs.hom _
  have hStalkIso : ∀ y : X, IsIso (e.hom.stalkMap y) :=
    And.right ((isIso_iff_isIso_stalkMap e.hom).mp inferInstance)
  have _inst := hStalkIso x
  have hswap : (fA.stalkMap x).hom.FormallySmooth ↔
      ((e.hom ≫ fB).stalkMap x).hom.FormallySmooth :=
    hmapHom.symm ▸ hcancelLeft
  have hcompHom : ((e.hom ≫ fB).stalkMap x).hom =
      (e.hom.stalkMap x).hom.comp (fB.stalkMap (e.hom x)).hom :=
    congrArg CommRingCat.Hom.hom hcomp
  have hcancel : ((e.hom ≫ fB).stalkMap x).hom.FormallySmooth ↔
      (fB.stalkMap (e.hom x)).hom.FormallySmooth :=
    hcompHom.symm ▸ RingHom.FormallySmooth.respectsIso.cancel_right_isIso
      (fB.stalkMap (e.hom x)) (e.hom.stalkMap x)
  have hFC : (fA.stalkMap x).hom.FormallySmooth ↔
      (fB.stalkMap (e.hom x)).hom.FormallySmooth :=
    hswap.trans hcancel
  exact hx (RingHom.FormallySmooth.toAlgebra (hFC.mpr hfs))

end HodgeAtoms
